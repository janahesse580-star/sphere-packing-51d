"""Optional kernel replays of a Lean NDJSON export. No network access.
Use binaries from the pinned Lean toolchain. This script only orchestrates
and records checks. It does not implement or modify any checker.
"""
import argparse,hashlib,os,sys,time,json,shutil,subprocess as sp
from pathlib import Path
if not __debug__: raise RuntimeError('Enable assertions')
commands={
    'main':['leanchecker','--from-export'],
    'strict':['leanchecker-paranoid','--from-export'],
    'nanoda':['nanoda_bin'],
    'lean4lean':['lean4lean','--import'],
    'leche':['con-leche'],
    'ron':['con-ron']}
def digest(f):
    with f.open('rb') as g:return hashlib.file_digest(g,'sha256').hexdigest()
def counts(proof):
    # NDJSON 3.1, one Lean declaration per top-level declaration record.
    # lean4lean counts the four quotient declarations as a single group.
    # Counting is diagnostic. Only zero exit statuses can pass.
    tags=(b'{"thm":',b'{"def":',b'{"inductive":',b'{"axiom":',b'{"opaque":',b'{"quot":')
    total=quot=0
    with proof.open("rb") as f:
        meta=json.loads(next(f))["meta"]
        assert meta["format"]["version"]=="3.1.0"
        for s in f:
            if s.startswith(tags):
                total+=1
                if s.startswith(tags[-1]):quot+=1
    assert total>0 and quot in (0,4)
    return total,total-max(0,quot-1)
def check(proof,out,ident,nt,expected):
    exe,*args=commands[ident]
    if ident in {'leche','ron'}:
        args.extend(['--verified','--jobs='+str(nt),'--progress=120s'])
    print('Mode',ident,'arguments',args,flush=True)
    path=shutil.which(exe)
    if not path:raise RuntimeError('Missing executable: '+exe)
    print(ident,'executable SHA256',digest(Path(path)),flush=True)
    arg=proof
    if ident=='nanoda':
        arg=out/(proof.stem+'-nanoda-config.json')
        cfg=dict(use_stdin=False,export_file_path=str(proof),
            permitted_axioms=['propext','Classical.choice','Quot.sound'],
            unpermitted_axiom_hard_error=True,num_threads=nt,stack_size_bytes=67108864,
            nat_extension=True,string_extension=True)
        arg.write_text(json.dumps(cfg),'utf8')
    dst=out/(proof.stem+'-'+ident+'.log')
    t=time.monotonic()
    with dst.open('wb') as f:
        p=sp.run([path,*args,str(arg)],stdin=sp.DEVNULL,stdout=f,stderr=sp.STDOUT,cwd=out)
    sec=round(time.monotonic()-t,2)
    print(ident,'exit',p.returncode,'seconds',sec,'log bytes',dst.stat().st_size,flush=True)
    with dst.open('rb') as f:
        f.seek(max(0,dst.stat().st_size-450))
        tail=f.read()
        if tail:print(tail.decode('utf8',errors='replace'),flush=True)
    if p.returncode!=0:return False
    if ident in {'main','strict'} and b'kernel accepts the solution' not in tail:return False
    if ident in {'leche','ron'} and ('accepted %d declarations (--verified)'%expected[0]).encode() not in tail:
        return False
    if ident=='lean4lean' and ('checked %d declarations'%expected[1]).encode() not in tail:return False
    return True
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    p.add_argument('modes',nargs='+',choices=list(commands))
    p.add_argument('--out',type=Path)
    p.add_argument('--threads',type=int,choices=range(1,9),default=2)
    p.add_argument('--sha256',help='Expected SHA256 of the already audited export')
    o=p.parse_args()
    proof=o.file.resolve(strict=True)
    out=o.out.resolve() if o.out else proof.parent
    out.mkdir(parents=True,exist_ok=True)
    a=digest(proof)
    print(proof.name,proof.stat().st_size,'SHA256',a,flush=True)
    if o.sha256:assert o.sha256.lower()==a
    os.environ['LEAN_NUM_THREADS']=str(o.threads)
    expected=counts(proof)
    print('File declarations and grouped count',*expected,flush=True)
    failed=[]
    for ident in o.modes:
        if not check(proof,out,ident,o.threads,expected):failed.append(ident)
    assert a==digest(proof),'Proof changed during checking'
    if failed:raise SystemExit('Incomplete checks: '+str(failed))
    print('PASS requested replays',o.modes,flush=True)


