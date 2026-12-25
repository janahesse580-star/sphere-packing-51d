"""Export and audit the dimension-51 proof, then use recheck.py for independent replay.
No earlier logs, research notebooks or generated files outside this project are read.
Requires a completed Lean build unless --inspect or --direct is selected.
"""
from pathlib import Path
import argparse, hashlib, json, subprocess as sp, time
if not __debug__:raise RuntimeError("Enable assertions")
base=Path(__file__).resolve().parent

def roots():
    groups=[
      ('PackingM.N51','bound'),
      ('PackingStudy.Earlier51','original_bound centered_bound price_source price_centered'),
      ('PackingStudy.Origin','minimumO51 minimumN51'),
      ('MPlus.D51','improved factor_lt charge charge_lt'),
      ('MPlus.Review.Row51','original centered'),
      ('SpherePacking51','comparison saved upper arbitrary')]
    return [a+'.'+b for a,names in groups for b in names.split()]

def collect():
    def names(prefix,words):return {prefix+'.'+x for x in words.split()}
    n='PackingM.N51'
    h='PackingStudy.Shell51'
    c='PackingStudy.Earlier51'
    m='MPlus.D51'
    return {
      'roots':set(roots()),
      'unrestricted':{'PackingM.all_closed_packings','PackingM.Certificate.unrestricted',
        'PackingStudy.Budget.Certificate.unrestricted','PackingM.Certificate.Periodic.periodic_energy',
        'PackingStudy.Budget.Certificate.Periodic.periodic_energy'},
      'new':names(m,'matrices reducedChecked reduced_ok contactChecked contact_ok foundation checked interval bound') |
            names(n,'matrix_proof freqChecked freq_ok spaceChecked space_ok interior_ok covered outside'),
      'partition':{f'{n}.piece{i}_ok' for i in range(324)} | {f'{n}.region{i}' for i in range(323)},
      'previous':names(c,'verified original_interval centered_interval') |
        names(h,'allowance exact_total reduced_check reduced_ok') |
        {'PackingM.O51.matrix_proof','PackingStudy.Fourier51.freq_pos'},
      'shells':{f'{h}.{k}{i}' for i in range(21) for k in ('edge','sign')} |
        {f'PackingStudy.Caps51.ok{i}' for i in (52,76,77,101,126,151,176,177,202,203,229)},
      'objects':names(m,'factor expense input candidate') | names(n,'kernel input') |
        names('PackingStudy.Review.D51','prior adjusted') | {'PackingM.O51.kernel','SpherePackingConstant'}}

def export(dest,project,direct=False):
    assert not dest.exists(),'Refuse to replace existing file. Supply --inspect for a saved export.'
    t=time.monotonic()
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open('xb') as file:
        sp.run([*(() if direct else ('lake','env')),'leanexport','SpherePacking51','--',*roots()],
            cwd=project,stdout=file,stdin=sp.DEVNULL,check=True)
    print('Export',len(roots()),'root theorems in',round(time.monotonic()-t,2),'s',flush=True)
def audit(path):
    categories=collect()
    required=set.union(*categories.values())
    ns={0:''};axioms=[];found={};theorems=definitions=0
    forbidden={'sorryAx','admit','sorry','native_decide','trustCompiler','ofReduceBool','ofReduceNat'}
    start=time.monotonic()
    h=hashlib.sha256()
    with path.open('rb') as stream:
        first=stream.readline()
        h.update(first)
        meta=json.loads(first)['meta']
        print('Metadata',json.dumps(meta,sort_keys=True),flush=True)
        assert meta['lean']['version']=='4.37.0'
        assert meta['format']['version']=='3.1.0'
        for row,line in enumerate(stream,2):
            h.update(line)
            if b'"in":' in line and (b'"str":' in line or b'"num":' in line):
                j=json.loads(line)
                if 'in' not in j:continue
                d=j.get('str') or j.get('num')
                if not isinstance(d,dict):continue
                prefix=ns[d['pre']]
                piece=str(d.get('str',d.get('num')))
                assert piece not in forbidden,piece
                assert j['in'] not in ns
                ns[j['in']]=(prefix+'.' if prefix else '')+piece
            elif b'"axiom":' in line:
                d=json.loads(line)['axiom']
                assert not d['isUnsafe']
                axioms.append(ns[d['name']])
            elif b'"thm":' in line or b'"def":' in line:
                record=json.loads(line)
                if 'thm' in record:theorems+=1
                if 'def' in record:definitions+=1
                d=record.get('thm') or record.get('def')
                if not d:continue
                title=ns[d['name']]
                if title in required:
                    assert title not in found
                    assert not d.get('isUnsafe',False) and d.get('safety','safe')=='safe'
                    if title not in categories['objects']:assert 'thm' in record
                    found[title]=d['type']
    last=ns[json.loads(line)['thm']['name']]
    print('Bytes',path.stat().st_size,'SHA256',h.hexdigest())
    print('Lines',row,'definitions',definitions,'theorems',theorems,'last',last)
    print('Axioms',sorted(axioms))
    assert sorted(axioms)==['Classical.choice','Quot.sound','propext']
    assert last==roots()[-1],last
    for k,items in categories.items():
        missing=items-found.keys()
        print('Coverage',k,len(items)-len(missing),'of',len(items))
        if missing:print('Missing',sorted(missing)[:14])
    assert required<=found.keys(),'Missing declarations'
    print('PASS closure',len(found),'tracked declarations in',round(time.monotonic()-start,2),'s',flush=True)
def match(a,b):
    size=0
    h=hashlib.sha256()
    with a.open('rb') as x,b.open('rb') as y:
        while True:
            s=x.read(1048576);t=y.read(1048576)
            assert s==t,('Mismatch at or after byte',size)
            if not s:break
            size+=len(s);h.update(s)
    assert size
    print('PASS identical bytes',size,'SHA256',h.hexdigest(),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file',type=Path)
    p.add_argument('--project',type=Path,default=base)
    p.add_argument('--inspect',action='store_true',help='Use an existing export')
    p.add_argument('--compare',type=Path,help='Compare byte for byte with an already audited export')
    p.add_argument('--direct',action='store_true',help='Use an already prepared LEAN_PATH')
    args=p.parse_args()
    if not args.inspect:export(args.file,args.project,args.direct)
    audit(args.file)
    if args.compare:match(args.file,args.compare)
