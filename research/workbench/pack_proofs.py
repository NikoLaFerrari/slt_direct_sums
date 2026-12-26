from pathlib import Path
import sys
import re, json, lzma, tarfile
from tempfile import TemporaryDirectory
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
sys.path.insert(0,str(Path('project/search').resolve()))
from replay_support_proofs import regenerate,BASE
from replay_proofs import digest
def tasks():
 for row in sorted(Path('minimal').glob('*.drat')):
    label=row.stem
    mode,shape,case,kind=re.match(r'(cut|dense|enh)-([TB]{6})-(-?[0-9])(?:-(0[01]))?$',label).groups()
    case=int(case)
    options=dict(project_cost=True,cut_caps=True,case=case)
    if mode=='cut':options['residual_rank']=True
    if mode=='enh':options['double_cycles']=True
    if kind=='01':options['pure_layers']=True
    yield dict(kind='support',shape=shape,options=options,proof=row.name)
def inspect(row):
    with TemporaryDirectory() as work:
        cnf=Path(work)/'check.cnf'
        regenerate(row,cnf)
        if 'cnf_sha256' in row:
            assert digest(cnf)==row['cnf_sha256'],row
            return
        src=Path(row['proof']).with_suffix('.cnf')
        assert digest(cnf)==digest(src),row
        with src.open() as fp:header=fp.readline().split()
        row.update(cnf_sha256=digest(cnf),variables=int(header[-2]),clauses=int(header[-1]),drat_sha256=digest(Path('minimal')/row['proof']))
        print(row['proof'],row['variables'],row['clauses'],flush=True)
        return row
if __name__=='__main__':
    items=sorted(tasks(),key=lambda x:(x['shape'],x['options']['case']))
    assert sorted((x['shape'].count('T'),x['options']['case']) for x in items)==[(t,k) for t in range(2,7) for k in range(-1,t)]
    old=[]
    for stem in ('six_proofs','support_proofs'):
        old.extend(json.loads((BASE/(stem+'.json')).read_text()))
    with ProcessPoolExecutor(4,mp_context=get_context('fork')) as pool:
        list(pool.map(inspect,old));print('Legacy CNF digests all reproduced',flush=True)
        new=list(pool.map(inspect,items))
    target=BASE/'ternary_pair_proofs.tar.xz'
    with lzma.open(target,'wb',preset=3) as compressed,tarfile.open(fileobj=compressed,mode='w|') as bundle:
        for row in new:
            src=Path('minimal')/row['proof']
            bundle.add(src,arcname=src.name)
    (BASE/'ternary_pair_proofs.json').write_text(json.dumps(new,indent=2)+'\n')
    print('Totals',sum(r['variables'] for r in new),sum(r['clauses'] for r in new),target.stat().st_size)
