from pathlib import Path
import subprocess,tarfile,json,os
from replay_proofs import digest
from five_bit_search import tasks
from collections import Counter
import sys
def package(tasklist,dest):
    archive=dest.with_suffix('.tar.xz')
    manifest=[]
    sizes=Counter()
    with archive.open('wb') as out,subprocess.Popen(['xz','-5','-T4','--stdout'],stdin=subprocess.PIPE,stdout=out) as compress:
        with tarfile.open(fileobj=compress.stdin,mode='w|',format=tarfile.GNU_FORMAT) as bundle:
            for info,here,stem in tasklist:
                cnf=here/(stem+'.cnf')
                with cnf.open() as src:
                    a,b=map(int,src.readline().split()[-2:])
                cut=(here/'verified-cut').exists() and 's VERIFIED' in (here/'verified-cut').read_text().splitlines()
                suffix='.cut' if cut else '.drat'
                proof=here/(stem+suffix)
                assert 's VERIFIED' in (here/('verified-cut' if cut else 'verified')).read_text().splitlines(),stem
                for k,v in [('variables',a),('clauses',b),('proof_bytes',proof.stat().st_size),('cnf_bytes',cnf.stat().st_size)]:
                    sizes[k]+=v
                filename=stem+'.drat'
                manifest.append({**info,'variables':a,'clauses':b,'proof':filename,'cnf_sha256':digest(cnf),'drat_sha256':digest(proof)})
                ent=tarfile.TarInfo(filename)
                ent.size=proof.stat().st_size
                with proof.open('rb') as src:bundle.addfile(ent,src)
        compress.stdin.close()
        assert compress.wait()==0
    dest.with_suffix('.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(len(manifest),sizes,archive.stat().st_size,flush=True)
if __name__=='__main__':
    args=[]
    for q,m in tasks(Path('verified-planes.txt')):
        stem=f'TTsp-{q}-{m}'
        args.append((dict(q=q,mask=m),Path('tt-proof')/stem,stem))
    package(args,Path('project/search/five_bit_proofs'))
