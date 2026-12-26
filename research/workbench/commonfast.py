from pathlib import Path
src=Path('portfast.cpp').read_text()
src='''// Enumeration for the note "Symmetry in DS product witnesses".
// Run through orbit_labels.py, or supply n, number of loops, number
// of paired generators in that order. Each stdout row is a survivor.
// A field lists the distinguished source followed by the slot images.
// The inverse of each generator is implicit.
'''+src
for x in ['#include <map>\n','#include <random>\n']:
 src=src.replace(x,'')
src=src.replace('int root,rev,type;', 'int root,type;').replace('d.rev=v;','')
src=src.replace('void setup(int a,int b){','''// Number the subsets U of size four. Each one gives four consecutive
// vertices (U,i). Construct every possible step at its prescribed slot.
void setup(int a,int b){''').replace('int k=0;k<subsets.size();k++','int k=0;k<int(subsets.size());k++')
src=src.replace('d.y[l]=','''// A forbidden step is stored as a self edge.
     d.y[l]=''').replace('d.src[d.Nf]=','''// Every marked edge starts here and connects k to i.
     assert(d.Nf<35);
     d.src[d.Nf]=''')
src=src.replace('int score(const Config&c,int depth){','''// Nonzero output gives a rank-four obstruction. Components are formed
// once, on the full graph. Only the two ends of a marked edge have to
// be live when a component is used in a later round.
int score(const Config&c,int depth){''')
src=src.replace('vector<Rename> sym(','''// All slot permutations taking the marked generators in orig to the
// slots in dest. A paired generator can be reversed.
vector<Rename> sym(''').replace('void paircheck(','''// Exhaust all two-generator cases. For later pairs of the same kinds,
// expand the previously computed orbit representatives at their new slots.
void paircheck(''')
src=src.replace('Sigs extend(const Sigs', '''// Add a generator to each surviving prefix. Pair and triple checks
// consult complete lists of smaller survivors. Among the loops only,
// the new cycle key must be at least as large as all existing keys.
// The prefix itself need not be stored in this order.
Sigs extend(const Sigs''').replace('     if(choices[k][v].type<bound)continue;','''     if(ports[k][0]==ports[k][1]&&choices[k][v].type<bound)continue;''')
src=src.replace('for(int i=0;i<n;i++)cout<<t.p[i];cout<<" ";','for(int i=0;i<n;i++)cout<<t.p[i];if(j+1<m)cout<<" ";')
src=src.replace('if(argc!=4)return 1;',r'''if(argc!=4){cerr<<"usage: orbit_moves inputs loops pairs\n";return 1;}''')
src=src.replace('int typekey(Perm p)','int typekey(Perm p)')
src=src.replace('" marked types.', '" types.')
Path('project/search/orbit_moves.cpp').write_text(src)
