"""Control Tower V4.0. Single-user service behind an approved HTTPS reverse proxy."""
import os, sys, sqlite3, json, re, math, secrets, hmac, time, threading, argparse, hashlib, shutil
from pathlib import Path
from datetime import datetime, timezone, date
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlsplit, parse_qs
from contextlib import closing
ROOT=Path(__file__).resolve().parent
DATA=Path(os.environ.get('CT_DATA_DIR',str(ROOT/'data'))).resolve()
DB=DATA/'control_tower.sqlite3'; BACKUPS=DATA/'backups'; REFERENCE=DATA/'reference.json'
PORT=int(os.environ.get('PORT',os.environ.get('CT_PORT','8765'))); BIND=os.environ.get('CT_BIND','127.0.0.1')
ORIGIN=os.environ.get('CT_ORIGIN',os.environ.get('RENDER_EXTERNAL_URL',f'http://127.0.0.1:{PORT}')).rstrip('/'); URL=urlsplit(ORIGIN); HOST=URL.netloc
LOCAL=URL.scheme=='http' and URL.hostname in ('localhost','127.0.0.1') and BIND=='127.0.0.1'
USER=os.environ.get('CT_USER','operator'); PASSWORD=os.environ.get('CT_PASSWORD',''); MAX=20*1024*1024
SESSION_TTL=8*3600; SESSIONS={}; LOCK=threading.Lock(); BACKUP_LOCK=threading.Lock(); ATTEMPTS=[]; BACKUP_ERROR=''
def connection():
    db=sqlite3.connect(DB,timeout=15);db.execute('PRAGMA journal_mode=WAL');db.execute('PRAGMA synchronous=FULL');return db

def init():
    DATA.mkdir(mode=0o700,parents=True,exist_ok=True); BACKUPS.mkdir(mode=0o700,exist_ok=True)
    with closing(connection()) as db,db:
        db.execute('CREATE TABLE IF NOT EXISTS snapshots (revision INTEGER PRIMARY KEY, saved_at TEXT NOT NULL, payload TEXT NOT NULL)')
        db.execute('CREATE TABLE IF NOT EXISTS preferences (id INTEGER PRIMARY KEY CHECK(id=1),revision INTEGER NOT NULL,payload TEXT NOT NULL)')
        db.execute("INSERT OR IGNORE INTO preferences VALUES(1,0,'{}')")
    os.chmod(DB,0o600)

def latest(db):
    row=db.execute('SELECT revision,payload FROM snapshots ORDER BY revision DESC LIMIT 1').fetchone()
    return (row[0],json.loads(row[1])) if row else (0,None)
def records(x,field):
    values=x.get(field,[])
    if not isinstance(values,list): raise ValueError('Invalid '+field)
    m={}
    for v in values:
        if not isinstance(v,dict) or not isinstance(v.get('id'),str) or not v['id'] or v['id'] in m: raise ValueError('Invalid or duplicate record ID in '+field)
        m[v['id']]=v
    return m

def validate(new,old):
    if not isinstance(new,dict) or new.get('version')!=2: raise ValueError('Invalid application state')
    fleet=records(new,'fleet'); records(new,'logs'); records(new,'commercial'); closeouts=records(new,'closeouts'); lifecycle=records(new,'vesselLifecycle')
    for vessel in fleet.values():
        if not isinstance(vessel.get('name'),str): raise ValueError('Missing vessel name')
        for field in ('voyages','notes','schedule','ops'): records(vessel,field)
        for item in records(vessel,'ops').values():
            if item.get('kind')=='prep':
                v=item.get('values')
                if not isinstance(v,dict) or any(not isinstance(v.get(k),str) for k in ('voyage','item','status','quantity','notes')): raise ValueError('Invalid preparation fields')
                no=v['voyage']; kind=v['item']
                if not re.fullmatch(r'[0-9]+',no) or kind not in ('cleaning','fw') or v['status'] not in ('Pending','Done','N/A'): raise ValueError('Invalid preparation status')
                canonical=lambda x: str(x).lstrip('0') or '0'
                if not any(x.get('status')=='firm' and canonical(x.get('no'))==canonical(no) for x in vessel.get('voyages',[])) or item.get('entity')!='prep-'+kind+'-'+canonical(no): raise ValueError('Preparation must reference existing firm voyage')
                if v['quantity'] and (kind!='fw' or not re.fullmatch(r'[0-9]+(?:\.[0-9]+)?',v['quantity']) or not math.isfinite(float(v['quantity']))): raise ValueError('Invalid FW requirement')
                if not isinstance(item.get('at'),str) or datetime.fromisoformat(item['at'].replace('Z','+00:00')).tzinfo is None: raise ValueError('Invalid preparation timestamp')
            if item.get('kind')=='lastbunker':
                v=item.get('values')
                if not isinstance(v,dict) or any(not isinstance(v.get(k),str) for k in ('date','voyage')): raise ValueError('Invalid last bunker fields')
                if v['date'] and (not re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2}',v['date']) or datetime.strptime(v['date'],'%Y-%m-%d').date().isoformat()!=v['date']): raise ValueError('Invalid last bunker date')
                if v['voyage'] and not re.fullmatch(r'(?:V(?:OY)?\.?\s*)?[0-9]+',v['voyage'],re.I): raise ValueError('Invalid bunker voyage')
            if item.get('kind')=='fuelref':
                v=item.get('values'); keys=('grade','maximum','minimum','minimumDays','basis')
                if not isinstance(v,dict) or any(not isinstance(v.get(k),str) for k in keys) or v['grade'] not in ('hsfo','vlsfo','lsfo','mgo'): raise ValueError('Invalid bunker reference fields')
                ns={k:float(v[k]) for k in ('maximum','minimum','minimumDays') if v[k].strip()}
                if any(not math.isfinite(n) or n<0 for n in ns.values()) or ('maximum' in ns and 'minimum' in ns and ns['minimum']>ns['maximum']): raise ValueError('Invalid bunker reference limits')
            if item.get('kind')=='fuelplan':
                v=item.get('values'); keys=('grade','mode','speed','rate','reserve','reserveDays','lead','maxOnboard','maxStem','extra','nextPort','nextAt','source','legs','phaseAnchor','notes')
                if not isinstance(v,dict) or any(not isinstance(v.get(k),str) for k in keys): raise ValueError('Invalid bunker plan fields')
                if v['grade'] not in ('hsfo','vlsfo','lsfo','mgo') or not v['mode'].strip() or not v['source'].strip(): raise ValueError('Missing bunker plan basis')
                def val(k):
                    if not v[k].strip(): return None
                    n=float(v[k]);
                    if not math.isfinite(n) or n<0: raise ValueError('Invalid bunker plan quantity')
                    return n
                ns={k:val(k) for k in ('speed','rate','reserve','reserveDays','lead','maxOnboard','maxStem','extra')}
                if any(ns[k] is None for k in ('rate','lead','extra')) or (ns['reserve'] is None and (ns['reserveDays'] is None or ns['rate']==0)): raise ValueError('Missing rate, lead, extra or reserve')
                if any(ns[k] is not None and ns[k]<=0 for k in ('maxOnboard','maxStem')): raise ValueError('Invalid bunker limit')
                if bool(v['nextPort'].strip())!=bool(v['nextAt']): raise ValueError('Incomplete supply opportunity')
                for k in ('nextAt','phaseAnchor'):
                    if v[k]:
                        t=datetime.fromisoformat(v[k]);
                        if t.tzinfo is not None or 'T' not in v[k]: raise ValueError('Invalid SGT local timestamp')
                if v['legs'].strip() and not v['phaseAnchor']: raise ValueError('Missing phase anchor')
                for l in v['legs'].splitlines():
                    if not l.strip(): continue
                    fields=l.split('|',2)
                    if len(fields)!=3 or not fields[2].strip(): raise ValueError('Invalid bunker phase')
                    h,r=map(float,fields[:2]);
                    if not math.isfinite(h) or not math.isfinite(r) or h<=0 or r<0: raise ValueError('Invalid bunker phase')
        for item in records(vessel,'schedule').values():
            if not isinstance(item.get('text'),str): raise ValueError('Invalid schedule text')
            if 'mode' in item:
                if item['mode']!='replace': raise ValueError('Invalid schedule revision mode')
                try:
                    if datetime.fromisoformat(item['createdAt'].replace('Z','+00:00')).tzinfo is None: raise ValueError()
                except (KeyError, TypeError, AttributeError, ValueError): raise ValueError('Invalid schedule revision timestamp')
    # Independent closeout events must reference an actual firm voyage.
    for e in closeouts.values():
        vessel=fleet.get(e.get('vessel')); no=e.get('no')
        if not vessel or not isinstance(no,str) or not re.fullmatch(r'[0-9]+',no) or not any(v.get('status')=='firm' and str(v.get('no','')).lstrip('0')==no.lstrip('0') for v in vessel.get('voyages',[])): raise ValueError('Closeout must reference an existing firm voyage')
        if e.get('operational') not in ('Open','Completed','Cancelled') or e.get('commercial') not in ('Open','Closed') or not isinstance(e.get('note'),str): raise ValueError('Invalid closeout status')
        try:
            at=datetime.fromisoformat(e['at'].replace('Z','+00:00'))
            if at.tzinfo is None: raise ValueError()
            if e['operational']=='Open':
                if e.get('date')!='': raise ValueError()
            elif not isinstance(e.get('date'),str) or date.fromisoformat(e['date']).isoformat()!=e['date']: raise ValueError()
        except (ValueError, KeyError, TypeError, AttributeError): raise ValueError('Invalid closeout date')
        checks=e.get('checks')
        if not isinstance(checks,dict): raise ValueError('Invalid closeout checklist')
        for k,n in (('operational',4),('commercial',7)):
            a=checks.get(k)
            if not isinstance(a,list) or len(a)!=n or any(x not in ('Pending','Done','N/A') for x in a): raise ValueError('Invalid closeout checklist')
        if e['commercial']=='Closed' and (e['operational']=='Open' or 'Pending' in checks['commercial']): raise ValueError('Commercial closeout incomplete')
    for e in lifecycle.values():
        if e.get('vessel') not in fleet or e.get('status') not in ('Archived','Active') or not isinstance(e.get('recipient'),str) or not isinstance(e.get('note'),str): raise ValueError('Invalid vessel lifecycle record')
        try:
            at=datetime.fromisoformat(e['at'].replace('Z','+00:00'))
            if at.tzinfo is None or date.fromisoformat(e['date']).isoformat()!=e['date']: raise ValueError()
        except (ValueError, KeyError, TypeError, AttributeError): raise ValueError('Invalid vessel lifecycle date')
    if not old: return
    def preserve(before,after,field):
        a,b=records(before,field),records(after,field)
        if any(k not in b or b[k]!=v for k,v in a.items()): raise ValueError('Existing '+field+' cannot be removed or changed')
        if list(a)!=[k for k in b if k in a]: raise ValueError('Existing record order changed')
    for field in ('logs','commercial','closeouts','vesselLifecycle'): preserve(old,new,field)
    oldfleet=records(old,'fleet')
    for key,v in oldfleet.items():
        if key not in fleet: raise ValueError('Existing vessel cannot be removed')
        nv=fleet[key]
        for field in ('voyages','notes','schedule','ops'): preserve(v,nv,field)
        # Existing vessel metadata is immutable; append profile revisions under ops.
        for k,value in v.items():
            if k not in ('voyages','notes','schedule','ops') and nv.get(k)!=value: raise ValueError('Existing vessel metadata cannot be overwritten')


def initialize(backup=None):
    init()
    bundled=json.loads((ROOT/'initial-data.json').read_text())
    if not REFERENCE.exists():
        temp=REFERENCE.with_suffix('.tmp');temp.write_text(json.dumps({k:v for k,v in bundled.items() if k!='state'},ensure_ascii=False));os.chmod(temp,0o600);os.replace(temp,REFERENCE)
    with closing(connection()) as db,db:
        db.execute('BEGIN IMMEDIATE');rev,old=latest(db)
        if old is not None:
            if backup: raise ValueError('Existing database: initial import refused. Use append-only merge or a separate recovery database.')
            print('Existing database retained.');return
        state=json.loads(Path(backup).read_text()) if backup else bundled['state'];validate(state,None)
        db.execute('INSERT INTO snapshots VALUES(?,?,?)',(1,datetime.now(timezone.utc).isoformat(),json.dumps(state,ensure_ascii=False,allow_nan=False)))
    print('Initialized with '+str(len(state['fleet']))+' vessel records.')

def backup(kind='manual',dest=None):
    with BACKUP_LOCK:
        when=datetime.now(timezone.utc); name={'daily':when.strftime('%Y-%m-%d'),'weekly':when.strftime('%G-W%V'),'monthly':when.strftime('%Y-%m')}.get(kind,when.strftime('%Y%m%dT%H%M%S%fZ'))
        path=Path(dest) if dest else BACKUPS/(kind+'-'+name+'.sqlite3')
        if path.exists():return path
        tmp=path.with_suffix('.tmp');tmp.unlink(missing_ok=True)
        try:
            with closing(connection()) as src,closing(sqlite3.connect(tmp)) as dst:
                src.backup(dst);assert dst.execute('PRAGMA integrity_check').fetchone()[0]=='ok'
                rev,state=latest(dst);validate(state,None)
            os.chmod(tmp,0o600);os.replace(tmp,path)
        finally:tmp.unlink(missing_ok=True)
        return path

def schedule_backups():
    global BACKUP_ERROR
    while True:
        try:
            for kind,n in [('daily',7),('weekly',4),('monthly',12)]:
                backup(kind);files=sorted(BACKUPS.glob(kind+'-*.sqlite3'),reverse=True)
                for f in files[n:]:f.unlink()
            BACKUP_ERROR=''
        except Exception as e:BACKUP_ERROR=type(e).__name__;print('Scheduled backup failed:',BACKUP_ERROR,file=sys.stderr)
        time.sleep(900)

def status():
    files=list(BACKUPS.glob('*.sqlite3'));return {'count':len(files),'latest':datetime.fromtimestamp(max((p.stat().st_mtime for p in files),default=0),timezone.utc).isoformat() if files else None,'error':BACKUP_ERROR}

def prefs_valid(p):
    if not isinstance(p,dict) or len(json.dumps(p))>24000:raise ValueError('Invalid preference object')
    allowed={'dark','compact','order','widths','hiddenModules','workspaceGroups'}
    if set(p)-allowed:raise ValueError('Unknown preference keys')
    for k in ('dark','compact'):
        if k in p and not isinstance(p[k],bool):raise ValueError('Invalid appearance')
    if 'order' in p and (not isinstance(p['order'],list) or any(not isinstance(x,str) or len(x)>100 for x in p['order'])):raise ValueError('Invalid column order')
    if 'widths' in p and (not isinstance(p['widths'],dict) or any(not isinstance(x,(str,int,float)) or len(str(x))>40 for x in p['widths'].values())):raise ValueError('Invalid widths')
    modules={'fleet','history','closeout','completed','potential','master','archive','gantt','tc','fuelplan','audit'}
    def keys(v):return isinstance(v,list) and all(isinstance(x,str) and x in modules for x in v) and len(v)==len(set(v))
    if 'hiddenModules' in p and not keys(p['hiddenModules']):raise ValueError('Invalid hidden modules')
    if 'workspaceGroups' in p:
        g=p['workspaceGroups'];
        if not isinstance(g,dict) or set(g)!={'WORKSPACE','OPERATIONS','SYSTEM'} or not all(keys(v) for v in g.values()):raise ValueError('Invalid workspace groups')
        flat=sum(g.values(),[])+p.get('hiddenModules',[])
        if len(flat)!=len(set(flat)):raise ValueError('Duplicate modules')

LOGIN='''<!doctype html><html><head><meta name="viewport" content="width=device-width,initial-scale=1"><title>Control Tower — sign in</title><style>body{font:16px system-ui;background:#f3f6f3;color:#203429;margin:0;display:grid;place-items:center;min-height:100vh}main{box-sizing:border-box;background:white;padding:32px;border:1px solid #d6dfd6;border-radius:12px;width:min(420px,94vw)}h1{font-size:24px}label,input,button{display:block;width:100%;box-sizing:border-box}input{font:inherit;padding:12px;margin:6px 0 18px;border:1px solid #aab9ad;border-radius:6px}button{font:inherit;padding:12px;background:#305b43;color:white;border:0;border-radius:6px}p{color:#54695a}</style></head><body><main><h1>Shipping Control Tower</h1><p>V4.0 Personal Edition · authorized access only</p><form method="post" action="/login"><label>Username<input name="username" autocomplete="username" required></label><label>Password<input type="password" name="password" autocomplete="current-password" required></label><button>Sign in</button></form>MESSAGE</main></body></html>'''
class Handler(BaseHTTPRequestHandler):
    def log_message(self,*args):pass
    def send_body(self,status,body=b'',ctype='application/json',extra=None):
        if not isinstance(body,bytes):body=json.dumps(body,ensure_ascii=False).encode()
        self.send_response(status);self.send_header('Content-Type',ctype);self.send_header('Content-Length',str(len(body)))
        headers={'Cache-Control':'no-store','X-Content-Type-Options':'nosniff','Referrer-Policy':'same-origin','X-Frame-Options':'DENY','Content-Security-Policy':"default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; connect-src 'self'; img-src 'self' data:; object-src 'none'; frame-ancestors 'none'; base-uri 'none'; form-action 'self'"}
        if not LOCAL:headers['Strict-Transport-Security']='max-age=31536000'
        for k,v in (headers| (extra or {})).items():self.send_header(k,v)
        self.end_headers();self.wfile.write(body)
    def host_ok(self):
        if self.headers.get('Host')!=HOST:self.send_body(403,{'error':'Invalid host'});return False
        return True
    def cookie(self):
        from http.cookies import SimpleCookie
        try:c=SimpleCookie(self.headers.get('Cookie',''));return c['ct_session'].value if 'ct_session' in c else ''
        except Exception:return ''
    def authorized(self):
        token=self.cookie();
        with LOCK:return bool(token and SESSIONS.get(token,0)>time.time())
    def cookie_header(self,token,maxage):return f'ct_session={token}; Path=/; HttpOnly; SameSite=Strict; Max-Age={maxage}'+('' if LOCAL else '; Secure')
    def guard(self,post=False):
        if self.headers.get('X-Control-Tower')!='1' or (post and self.headers.get('Origin')!=ORIGIN) or (not post and self.headers.get('Origin') not in (None,ORIGIN)):
            self.send_body(403,{'error':'Invalid request origin'});return False
        return True
    def read(self,limit=MAX):
        n=int(self.headers.get('Content-Length','0'))
        if not 0<n<=limit:raise ValueError('Invalid payload size')
        return self.rfile.read(n)
    def read_json(self):
        if self.headers.get('Content-Type','').split(';')[0]!='application/json':raise ValueError('JSON required')
        return json.loads(self.read())
    def login(self):
        if self.headers.get('Origin')!=ORIGIN:self.send_body(403,{'error':'Invalid login origin'});return
        now=time.time()
        with LOCK:
            ATTEMPTS[:]=[x for x in ATTEMPTS if now-x<300]
            if len(ATTEMPTS)>=8:self.send_body(429,b'Too many login attempts. Try again in five minutes.','text/plain');return
            ATTEMPTS.append(now)
        d=parse_qs(self.read(4096).decode());u=d.get('username',[''])[0];p=d.get('password',[''])[0]
        if not (hmac.compare_digest(u.encode(),USER.encode()) & hmac.compare_digest(p.encode(),PASSWORD.encode())):
            self.send_body(401,LOGIN.replace('MESSAGE','<p>Invalid username or password.</p>').encode(),'text/html; charset=utf-8');return
        token=secrets.token_urlsafe(32)
        with LOCK:
            for k in list(SESSIONS):
                if SESSIONS[k]<now:del SESSIONS[k]
            SESSIONS[token]=now+SESSION_TTL;ATTEMPTS.clear()
        self.send_body(303,extra={'Location':'/','Set-Cookie':self.cookie_header(token,SESSION_TTL)})
    def do_GET(self):
        if not self.host_ok():return
        # Browser links can include tracking or cache-busting query parameters.
        # Route by pathname, not the complete request target.
        self.path=urlsplit(self.path).path or '/'
        page=self.path in ('/','/index.html','/login','/login/')
        api=self.path=='/api' or self.path.startswith('/api/')
        if not self.authorized():
            if api:
                self.send_body(401,{'error':'Sign in required'})
            elif page:
                self.send_body(200,LOGIN.replace('MESSAGE','').encode(),'text/html; charset=utf-8')
            else:
                self.send_body(303,extra={'Location':'/login'})
            return
        if self.path in ('/login','/login/'):
            self.send_body(303,extra={'Location':'/'})
            return
        if self.path in ('/','/index.html'):
            self.send_body(200,(ROOT/'index.html').read_bytes(),'text/html; charset=utf-8')
            return
        if self.path=='/api/backup/download':
            # Authenticated download, same-site cookies, no cross-origin CORS.
            try:p=backup('manual');self.send_body(200,p.read_bytes(),'application/octet-stream',{'Content-Disposition':f'attachment; filename="{p.name}"'})
            except Exception:self.send_body(500,{'error':'Backup failed'})
            return
        if not self.guard():return
        try:
            if self.path=='/api/reference':self.send_body(200,REFERENCE.read_bytes());return
            if self.path=='/api/backup/status':self.send_body(200,status());return
            with closing(connection()) as db:
                if self.path=='/api/state':rev,state=latest(db);self.send_body(200,{'revision':rev,'state':state})
                elif self.path=='/api/preferences':rev,p=db.execute('SELECT revision,payload FROM preferences WHERE id=1').fetchone();self.send_body(200,{'revision':rev,'preferences':json.loads(p)})
                else:self.send_body(404,{'error':'Not found'})
        except (sqlite3.Error,OSError):self.send_body(500,{'error':'Server data unavailable'})
    def do_POST(self):
        if not self.host_ok():return
        try:
            if self.path=='/login':self.login();return
            if not self.authorized():self.send_body(401,{'error':'Sign in required'});return
            if not self.guard(True):return
            data=self.read_json()
            if self.path=='/api/logout':
                with LOCK:SESSIONS.pop(self.cookie(),None)
                self.send_body(200,{'ok':True},extra={'Set-Cookie':self.cookie_header('',0)});return
            if self.path=='/api/backup':backup('manual');self.send_body(200,status());return
            with closing(connection()) as db,db:
                db.execute('BEGIN IMMEDIATE')
                if self.path=='/api/state':
                    rev,old=latest(db)
                    if data.get('revision')!=rev:self.send_body(409,{'error':'Concurrent edit: reload'});return
                    new=data['state'];validate(new,old);db.execute('INSERT INTO snapshots VALUES(?,?,?)',(rev+1,datetime.now(timezone.utc).isoformat(),json.dumps(new,ensure_ascii=False,allow_nan=False)))
                elif self.path=='/api/preferences':
                    rev=db.execute('SELECT revision FROM preferences WHERE id=1').fetchone()[0]
                    if data.get('revision')!=rev:self.send_body(409,{'error':'Concurrent preferences edit'});return
                    p=data['preferences'];prefs_valid(p);db.execute('UPDATE preferences SET revision=?,payload=? WHERE id=1',(rev+1,json.dumps(p,allow_nan=False)))
                else:self.send_body(404,{'error':'Not found'});return
                db.commit()
            self.send_body(200,{'revision':rev+1})
        except (ValueError,KeyError,TypeError,AttributeError) as e:self.send_body(400,{'error':str(e)[:200]})
        except (sqlite3.Error,OSError):self.send_body(500,{'error':'Database/server error'})

def main():
    parser=argparse.ArgumentParser();sub=parser.add_subparsers(dest='command');i=sub.add_parser('init');i.add_argument('--backup');sub.add_parser('serve');sub.add_parser('backup');v=sub.add_parser('verify');v.add_argument('file');args=parser.parse_args()
    if args.command=='init':initialize(args.backup);return
    if args.command=='verify':
        path=Path(args.file).resolve();
        with closing(sqlite3.connect(path.as_uri()+'?mode=ro',uri=True)) as db:
            if db.execute('PRAGMA integrity_check').fetchone()[0]!='ok':raise ValueError('Integrity check failed')
            rev,state=latest(db);validate(state,None);print(f'Verified revision {rev}; {len(state["fleet"])} vessel records.')
        return
    if not DB.exists() or not REFERENCE.exists():sys.exit('Initialize explicitly first: server.py init [--backup file.json]')
    if args.command=='backup':print(backup('manual'));return
    if args.command not in (None,'serve'):sys.exit('Invalid command')
    if len(PASSWORD)<16:sys.exit('Set CT_PASSWORD to a unique password of at least 16 characters.')
    if not LOCAL and (URL.scheme!='https' or not URL.hostname or URL.path or URL.query or URL.fragment):sys.exit('Set an approved HTTPS origin. Direct HTTP only allowed on loopback.')
    init();backup('prestart');threading.Thread(target=schedule_backups,daemon=True).start();print('Serving behind approved origin '+ORIGIN,flush=True);ThreadingHTTPServer((BIND,PORT),Handler).serve_forever()
if __name__=='__main__':main()
