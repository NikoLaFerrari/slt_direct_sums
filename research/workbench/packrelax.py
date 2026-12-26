from pathlib import Path
from packone import package
from mixed_three import encode
tasks=[]
for line in Path('mixedtasks.txt').read_text().splitlines():
    k,m,w=line.split()
    if k!='TTT':continue
    k,m,w='TAA',int(m),int(w)
    stem=f'{k}-{m}-{w}'
    here=Path('offline/results')/stem
    target=Path('offline/compare_relax.cnf')
    encode(target,k,m,w)
    assert target.read_bytes()==(here/(stem+'.cnf')).read_bytes(),stem
    tasks.append((dict(kinds=k,mask=m,budget=w),here,stem))
assert len(tasks)==18
print('All 18 formulas match',flush=True)
package(tasks,Path('project/search/mixed_three_relaxed_proofs'))
