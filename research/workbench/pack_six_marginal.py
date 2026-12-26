from pack_proofs import *
items=[dict(kind='six marginal',shape='TTTTBB',anchor=i,proof=f'sixsafe-TTTTBB-{i}-1.drat') for i in range(4)]
new=[inspect(t) for t in items]
target=BASE/'six_marginal_proofs.tar.xz'
with lzma.open(target,'wb',preset=3) as compressed,tarfile.open(fileobj=compressed,mode='w|') as bundle:
    for row in new:
        src=Path('minimal')/row['proof']
        bundle.add(src,arcname=src.name)
(BASE/'six_marginal_proofs.json').write_text(json.dumps(new,indent=2)+'\n')
print('Totals',sum(r['variables'] for r in new),sum(r['clauses'] for r in new),target.stat().st_size)
