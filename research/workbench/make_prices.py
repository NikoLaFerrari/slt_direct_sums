from pathlib import Path
src=Path('quick.cpp').read_text()
i=src.index('    cout<<t')
j=src.index('\n }',i)
src=src[:i]+'''    cout<<t<<" "<<m;
    for(M bits=m;bits;bits&=bits-1)cout<<" "<<prices.price[countr_zero(bits)];
    cout<<"\\n";'''+src[j:]
Path('pricegen.cpp').write_text(src)
h=Path('project/search/five_bit_cube.hpp');s=h.read_text()
if 'template <int MaxTriples' not in s:
    s=s.replace('  array<set<Mask>, 5> enumerate() const {','  template <int MaxTriples = 4>\n  array<set<Mask>, MaxTriples + 1> enumerate() const {').replace('array<set<Mask>, 5> output;', 'array<set<Mask>, MaxTriples + 1> output;').replace('if (t > 4 || shattered(s, 4))', 'if (t > MaxTriples || shattered(s, 4))')
    h.write_text(s)
