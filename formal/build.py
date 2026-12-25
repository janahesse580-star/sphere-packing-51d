"""Small-batch, dependency-first alternative to 'lake build'.
Use python -B -S build.py --cache on an empty installation.
With dependencies already present use python -B -S build.py.
Logs go to run-logs/ and never replace the distributed evidence.
"""
from pathlib import Path
import argparse,re,os,subprocess as sp,sys,time,json,hashlib
if not __debug__:raise SystemExit('Do not turn off assertions')
P=Path(__file__).resolve().parent
out=P/'run-logs'
banned=re.compile(r'\b(?:sorryAx|sorry|admit|axiom|native_decide|ofReduceNat|ofReduceBool|unsafe|implemented_by|trustCompiler)\b')
def modules():
    data={}
    def visit(m):
        f=P/(m.replace('.','/')+'.lean')
        if m in data or not f.is_file():return
        s=f.read_text('utf8')
        assert not banned.search(s),m
        deps=re.findall(r'^(?:public )?import ([\w.]+)',s,re.M)
        for y in deps:visit(y)
        data[m]=deps
    visit('SpherePacking51')
    assert len(data)==141,len(data)
    return data
def run(args,key):
    log=out/(key+'.log')
    start=time.monotonic()
    print('RUN',key,' '.join(args[:8]),flush=True)
    with log.open('wb')as f:r=sp.run(args,cwd=P,stdin=sp.DEVNULL,stdout=f,stderr=sp.STDOUT)
    raw=log.read_text('utf8',errors='replace')
    if r.returncode or re.search(r'sorryAx|declaration uses .sorry|^error:|native_decide',raw,re.M):
        print(raw[-1400:],flush=True)
        raise RuntimeError(key+' failed, see '+str(log))
    if 'build' in args:assert 'Build completed successfully' in raw
    print('PASS',key,round(time.monotonic()-start,2),'s',flush=True)
    return raw
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--width',type=int,choices=range(1,5),default=2)
    a.add_argument('--start',type=int,default=0,help='first unbuilt module index, zero-based')
    a.add_argument('--cache',action='store_true',help='explicitly get pinned mathlib build cache')
    a.add_argument('--list',action='store_true')
    a.add_argument('--fresh',action='store_true',help='also recheck imported artifacts with leanchecker')
    o=a.parse_args()
    os.environ['LEAN_NUM_THREADS']='1'
    d=modules();names=list(d)
    if o.list:
        for i,k in enumerate(names):print(i,k)
        return
    assert 0<=o.start<=len(d)
    out.mkdir(exist_ok=True)
    if o.cache:run(['lake','exe','cache','get',*sorted({j for a in d.values()for j in a if j.startswith('Mathlib.')})],'cache')
    assert '4.37.0' in run(['lake','env','lean','--version'],'version')
    for x in json.loads((P/'lake-manifest.json').read_bytes())['packages']:
        dep=P/'.lake/packages'/x['name']
        assert sp.check_output(['git','rev-parse','HEAD'],cwd=dep).decode().strip()==x['rev']
        assert not sp.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=dep)
    print('PASS pinned versions. Modules',len(names),flush=True)
    i=o.start
    while i<len(names):
        batch=names[i:i+o.width]
        run(['lake','--no-cache','build',*batch],f'batch-{i:03d}')
        i+=len(batch)
    last=run(['lake','--no-cache','build'],'lake')
    for n in ['upper','arbitrary','comparison','saved']:
        pat=f"'SpherePacking51.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        assert pat in last,n
    if o.fresh:run(['lake','env','leanchecker','--fresh','--verbose','SpherePacking51'],'fresh')
    print('PASS 141 Lean source files and four final theorem dependencies.',flush=True)
if __name__=='__main__':main()
