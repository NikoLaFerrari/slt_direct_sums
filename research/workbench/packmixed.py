from pathlib import Path
from packone import package
from mixed_three import encode
def candidates():
    tt={int(l.split()[0]) for l in open('go3.pending')}
    tq={1785663,1793887,4144923,4144925,16718619}
    for l in open('ord3.txt'):
        m,b,t,j,n,d=map(int,l.split())
        if m in tt:yield 'TTT',m,max(3*j-6*b-2*t,j+13-4*b-2*t)
        if m in tq:yield 'TTQ',m,j+15-4*b-2*t
expected=list(candidates())
assert len(expected)==23
Path('expected_mixed.txt').write_text(''.join(f'{k} {m} {w}\n' for k,m,w in expected))
tasks=[]
for k,m,w in expected:
    stem=f'{k}-{m}-{w}'
    here=Path('offline/results')/stem
    target=Path('offline/compare.cnf')
    encode(target,k,m,w)
    assert target.read_bytes()==(here/(stem+'.cnf')).read_bytes(),stem
    tasks.append((dict(kinds=k,mask=m,budget=w),here,stem))
print('All 23 formulas match',flush=True)
if __name__=='__main__':package(tasks,Path('project/search/mixed_three_proofs'))
