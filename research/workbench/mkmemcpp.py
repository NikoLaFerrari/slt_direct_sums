from pathlib import Path
src=Path('role.cpp').read_text()
s=src[:src.index('bool rw(')]
s+=r"""
double rho=.04;
int lower[16]={};
u missing(u *t,int n,int s){
 u seen=0,twice=0;
 for(int k=0;k<n*s;k+=s){twice|=seen&t[k];seen|=t[k];}
 return seen&~twice;
}
u trans[3][16];
void spread(int i,int h,u w,u F[3][M],u D[3][M]){
 for(int j=0;j<3;j++){
  u U=extract(w & prmask[j][0]&~mask0,j);
  D[j][h]=F[j][h]=U;
  if(option==0)continue;
  while(U){
   int id=countr_zero(U);U&=U-1;
   F[j][h]|=lower[id];
  }
 }
}
bool rw(int ord,u *x,int n,Fitness&h,int i,u *A,u*B){
 int start=h.before[i]=countall(x,n),last=start;
 int t=i-2;double extra=0.;
 while(last){
  if(ord==3)erase(x,n,1, 0);
  else{
   for(int j=0;j<a;j++)erase(x+j*b,b,1,B[j]);
   for(int j=0;j<b;j++)erase(x+j,a,b,A[j]);
  }
  for(int j=0;j<n;j++)if(x[j])x[j]=ord==3?peelordinary<3>(x[j]):peelordinary<2>(x[j]);
  int r=countall(x,n);
  if(r==last)break;
  extra+=.000015*r;
  last=r;
 }
 h.after[i]=last;
 if(last)h.val+=.13+double(last)/start*.9+.002*last+extra;
 else h.ok++;
 return !last;
}
Fitness score(const Config &v) {
 Fitness h{};
 u layers[E]={},g=0;
 for(int i=0;i<nn;i++)if(v[i]){
  h.used++;g|=v[i];
  for(u k=v[i];k;k&=k-1)layers[countr_zero(k)]^=corners[i];
 }
 if(!g){h.val=1000;return h;}
 h.ne=popcount(g);
 u A[3][M]={},B[3][M]={},F[3][M]={},D[3][M]={};
 for(int j=0;j<a;j++){
   u w=missing(layers+j*b,b,1);h.faults+=popcount(w);
   spread(1,j,w,B,D);
 }
 for(int j=0;j<b;j++){
   u w=missing(layers+j,a,b);h.faults+=popcount(w);
   spread(0,j,w,A,F);
 }
 h.val+=rho*h.faults;
 if(h.ne>h.used)h.val+=.018*(h.ne-h.used);
 u pool[M]={},p[E]={};
 for(int s=0;s<a*b;s++){
  pool[s/b]|=layers[s];p[s%b]|=layers[s];
 }
 rw(3,pool,a,h,0,nullptr,nullptr);rw(3,p,b,h,1,nullptr,nullptr);
 for(int i=0;i<3;i++){
  for(int j=0;j<a*b;j++)p[j]=extract(layers[j],i);
  rw(2,p,a*b,h,2+i,A[i],B[i]);
 }
 return h;
}
"""
s+=src[src.index('vector<u> seeds;'):]
s=s.replace('void init() {','void init() {\n  for(int k=0;k<16;k++)lower[k]=1|bit(k)|bit(k%4)|bit(k/4*4);')
s=s.replace('&& g.faults==0','').replace('double temp = .16 * exp(-5.0 * k / rounds);','double temp=(i%3==2?.048:.135)*exp(-4.2*k/rounds);')
Path('memslots.cpp').write_text(s)

