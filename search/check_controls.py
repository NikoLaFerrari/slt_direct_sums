"""Compare the exact joint SAT encoding to literal subset enumeration."""
import argparse
from itertools import combinations_with_replacement, product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from search_ds import encode, components, verify, model_rows


def controls(solver):
    tables=[((0,0),(0,1)),((0,1),(0,0)),((0,1),(0,1)),
            ((0,0,1),(0,1,0)),((0,1,2),(0,0,0))]
    counts={True:0,False:0}
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        for profile in combinations_with_replacement(tables,2):
            sizes=[len(a) for a,b in profile]
            words=list(product(*(range(n) for n in sizes)))
            for rank in [0,1,2]:
                spec=dict(mode="joint",profile=profile,rank=rank)
                brute=any(verify(spec,[w for i,w in enumerate(words) if mask>>i&1])
                          for mask in range(1,1<<len(words)))
                encode(spec,tmp/"test.cnf")
                with (tmp/"result").open("w") as out:
                    rc=subprocess.run([solver,str(tmp/"test.cnf")],stdout=out,check=False).returncode
                assert rc==(10 if brute else 20),(profile,rank,rc,brute)
                if brute:
                    assert verify(spec,model_rows(spec,tmp/"result"))
                counts[brute]+=1
    print(f"{sum(counts.values())} checks agreed: {counts[True]} SAT, {counts[False]} UNSAT.")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("solver",type=Path)
    controls(str(p.parse_args().solver.resolve()))
