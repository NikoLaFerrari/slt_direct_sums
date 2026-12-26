from pathlib import Path
src=Path('project/search/find_two_tag.cpp').read_text()
s=src[:src.index('Fitness score(')].replace('M = 5','M = 8').replace('constexpr int a = 3, b = 3;','int a,b,da[M],db[M];u allowed=0,mask0=0;int option=0;')
s=s.replace('int ok, used, ne;','int ok, used, ne, faults;')
s+=r"""
int violation(u*t,int m,int h,int pos){
 u seen=0,twice=0;
 for(int k=0;k<m*h;k+=h){twice|=seen&t[k];seen|=t[k];}
 return popcount(seen&~twice&~prmask[pos][0]);
}
void erase(u*x,int n,int s,u extra){
 u seen=0,twice=0;
 for(int k=0;k<n*s;k+=s){twice|=seen&x[k];seen|=x[k];}
 for(int k=0;k<n*s;k+=s)x[k]&=twice|extra;
}
bool rw(int ord,u *x,int n,Fitness&h,int i){
 int start=h.before[i]=countall(x,n),last=start;
 int t=i-2;
 while(last){
  if(ord==3)erase(x,n,1, (option&1)?0:mask0);
  else{
   for(int j=0;j<a;j++)if(da[j]!=t||(option&2))erase(x+j*b,b,1,0);
   for(int j=0;j<b;j++)if(db[j]!=t||(option&2))erase(x+j,a,b,0);
  }
  for(int j=0;j<n;j++)if(x[j])x[j]=ord==3?peelordinary<3>(x[j]):peelordinary<2>(x[j]);
  int r=countall(x,n);if(r==last)break;last=r;
 }
 h.after[i]=last;
 if(last)h.val+=0.7+double(last)/start;
 else h.ok++;
 return !last;
}
double rho=.04;
Fitness score(const Config &v) {
 Fitness h{};
 u layers[E]={},g=0;
 for(int i=0;i<nn;i++)if(v[i]){
  h.used++;g|=v[i];
  for(u k=v[i];k;k&=k-1)layers[countr_zero(k)]^=corners[i];
 }
 if(!g){h.val=1000;return h;}
 h.ne=popcount(g);
 for(int j=0;j<a;j++)h.faults+=violation(layers+j*b,b,1,da[j]);
 for(int j=0;j<b;j++)h.faults+=violation(layers+j,a,b,db[j]);
 h.val+=rho*h.faults;
 if(h.ne>h.used)h.val+=.08*(h.ne-h.used);
 u pool[M]={},p[E]={};
 for(int s=0;s<a*b;s++){
  pool[s/b]|=layers[s];p[s%b]|=layers[s];
 }
 auto fill=[&](u*p,int n,int*d){
  if(option&4)return;
  for(int j=0;j<n;j++){
   int h=steps[d[j]];
   p[j]|=((p[j]>>h)|(p[j]>>(2*h))|(p[j]>>(3*h)))&prmask[d[j]][0];
  }
 };
 fill(pool,a,da);fill(p,b,db);
 rw(3,pool,a,h,0);rw(3,p,b,h,1);
 for(int i=0;i<3;i++){
  for(int j=0;j<a*b;j++)p[j]=extract(layers[j],i);
  rw(2,p,a*b,h,2+i);
 }
 return h;
}
"""
s+=src[src.index('vector<u> seeds;'):]
s=s.replace('bool isgraph(u p) {','bool isgraph(u p) { if(p&~allowed)return false;')
i=s.index('  for (int i = 0; i < a; i++)',s.index('void init()'))
j=s.index('// One JSON array',i)
s=s[:i]+r"""  auto zero=[&](int i){return prmask[i][0];};
 mask0=(zero(0)&zero(1))|(zero(1)&zero(2))|(zero(0)&zero(2));
 for(int i=0;i<a;i++)for(int j=0;j<b;j++)if(da[i]!=db[j])allowed|=bit(i*b+j);
 for(int i=0;i<a;i++)for(int j=i+1;j<a;j++)for(int k=0;k<b;k++)for(int l=k+1;l<b;l++){
  u v=bit(i*b+k)|bit(i*b+l)|bit(j*b+k)|bit(j*b+l);
  if(isgraph(v))seeds.push_back(v);
 }
 u aux=0;
 if(popcount(allowed)<18){
  for(u k=allowed;k;k=(k-1)&allowed)if(isgraph(k))seeds.push_back(k);
 }else{
  for(int h=0;h<2000;h++){
   u v=(u(rng())|(u(rng())<<32))&allowed;
   for(int pass=0;pass<5;pass++){
    for(int i=0;i<a;i++){
     u r=(bit(b)-1)<<(i*b);
     if(popcount(v&r)==1)v&=~r;
    }
    for(int i=0;i<b;i++){
     u r=0;for(int j=0;j<a;j++)r|=bit(j*b+i);
     if(popcount(v&r)==1)v&=~r;
    }
   }
   if(v&&isgraph(v))seeds.push_back(v);
  }
 }
 assert(!seeds.empty());
}
"""+s[j:]
s=s.replace('int main() {','int main(int argc,char **argv){\n string A=argv[1],B=argv[2];a=A.size();b=B.size();for(int i=0;i<a;i++)da[i]=A[i]-48;for(int j=0;j<b;j++)db[j]=B[j]-48;\n option=atoi(argv[3]);rho=atof(argv[4]);').replace('rng.seed(118723);','rng.seed(atoi(argv[5]));').replace('constexpr int reps = 750, rounds = 15000;', 'int reps=atoi(argv[6]),rounds=18000;').replace("if (g.ok == 5 && g.used)", "if (g.ok == 5 && g.used && g.faults==0)").replace('f.print();','f.print(); cerr<<" faults "<<f.faults;')
Path('role.cpp').write_text(s)
