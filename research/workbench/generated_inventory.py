from pathlib import Path
import hashlib,json,collections
stage=Path.cwd()
archive=Path('/home/shin/Projects/slt_direct_sums/search')
assert stage.name=='.slt-overnight.EiT8nuNh'
hashes=set()
for a in archive.glob('*.json'):
 if a.with_suffix('.tar.xz').exists() or a.name=='certificates.json':
    m=json.loads(a.read_text())
    if not isinstance(m,list):continue
    for entry in m:
        if isinstance(entry,dict) and entry.get('drat_sha256'):
            hashes.add(entry['drat_sha256'])
def h(x):
    with x.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
cats={}
def add(c,p):
    if p.is_file()and not p.is_symlink():cats[str(p)]=[c,p.stat().st_size]
for p in Path('.').glob('*.cnf'):
 if not p.with_suffix('.drat').exists():
    with p.open('rb') as f:
        if f.read(6)==b'p cnf ':add('solver-input',p)
for p in Path('.').glob('go*-ordlim-*.err'):
    if p.stat().st_size>10000:add('progress-table',p)
for a in ['dpass.dat','v4pass.dat','v4audit.dat','zbits5-26.bin']:
    add('recomputed',Path(a))
for pattern in ['offline/results/*/*.cut','tt-proof/*/*.drat','tt-proof/*/*.cut','*.drat']:
 for p in Path('.').glob(pattern):
    if h(p) in hashes:
        add('archived',p)
        if p.parent==Path('.'):
            add('solver-input',p.with_suffix('.cnf'))
        elif p.parent.parent==Path('tt-proof'):
            if (p.parent/'verified').exists()or(p.parent/'verified-cut').exists():
                add('untrimmed',p.with_suffix('.raw'))
                if p.suffix=='.drat':add('untrimmed',p.with_suffix('.cut'))
counts=collections.Counter();sums=collections.Counter()
for c,n in cats.values():counts[c]+=1;sums[c]+=n
print(counts,sums,sum(sums.values()))
Path('generated_inventory.json').write_text(json.dumps(cats,indent=1))

