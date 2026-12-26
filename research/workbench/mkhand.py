from pathlib import Path
src=Path('portanneal.cpp').read_text()
src=src.replace('void step(Box&v){','void otherstep(Box&v){')
add=r"""
void fixup(Box &v){
 for(int i=0;i<3;i++){
   unsigned x=0;
   for(int a=i;a<27;a+=3)x^=v[a];
   if(x!=0)v[i+3*randn(9)]^=x;
 }
}
void step(Box&v){
 int a=already(v),u=a%3;
 int b=u+3*randn(9);
 if(a==b)return;
 int t=randn(100);
 if(t<10){swap(v[a],v[b]);return;}
 if(t<18){
  int w=randn(3);
  for(int j:{a-u,b-u})swap(v[j+u],v[j+w]);
  if(v[a-u+w]^v[b-u+w]^v[a]^v[b]){
    unsigned r=v[a-u+w]^v[b-u+w]^v[a]^v[b];int j=randn(9)*3;
    v[j+u]^=r;v[j+w]^=r;
  }return;
 }
 unsigned z;
 if(t<36)z=v[a];
 else if(t<47)z=v[already(v)];
 else if(t<55)z=v[a]^v[already(v)];
 else if(t<66)z=nonzero();
 else z=1u<<(4*randn(wid[2])+randn(wid[3]));
 v[a]^=z;v[b]^=z;
 if(t>=55&&randn(4)==0){
  int g=randn(3);v[a-u+g]^=z;v[b-u+g]^=z;
 }
}
"""
src=src.replace('void dump(',add+'\nvoid dump(')
src=src.replace('Fitness f=score(unbox(v));','fixup(v);Fitness f=score(unbox(v));')
src=src.replace('if(g.val<bf.val','assert(!u[0]);if(g.val<bf.val').replace('h.val=.116*h.nBad','h.val=.116*h.nBad').replace('if(h.nBad<=38','if(h.nBad<=32')
src=src.replace('return h;\n}\n\nusing Box','if(h.ok<5)h.val+=.3*(5-h.ok);return h;\n}\n\nusing Box')
Path("hand.cpp").write_text(src)
