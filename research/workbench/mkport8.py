from pathlib import Path
src=Path('port7.cpp').read_text()
s=src[:src.index('array<Four,4> mk2')]
s+=r"""
using AM=array<Four,4>;
vector<AM> types[5120][2];
void prepare2(){
 for(int e=0;e<5120;e++){
   int w=e/5,j=e%5;
   if(!test(can,w)||j<2||j==4)continue;
   for(int i=0;i<2;i++){
    if(w/stepA[i]%4)continue;
    int m=proj[i][w];
    int req=m/stepA[j]%4;
    int order[]={0,1,2,4,8,3,5,6,9,10,12,7,11,13,14};
    for(int q:order){
      if((q>>req&1)||q>=(1<<wid[j]))continue;
      AM A{};
      for(int p=0;p<256;p++){
        int g=0;
        for(int v=0;v<4;v++){
          int t=v+1,d=stepA[t],a=p/d%4;
          bool changes=(t==j)?!(q>>a&1):(a!=m/d%4&&(v||a));
          if(changes)g|=1<<v;
        }
        if(popcount(unsigned(g))==1)A[countr_zero(unsigned(g))][p/64]|=bit(p%64);
      }
      types[e][i].push_back(A);
      if(variant&1)break;
    }
   }
 }
}
inline void mor(AM&a,const AM&b){
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)a[i][j]|=b[i][j];
}
int switches(const State&t,const Four*p,int n,const Fitness&h){
 Masks cur{};int bads=0;
 for(int k=0;k<n;k++){
   int e=badlist[k];Masks tmp=cur;
   for(int i=0;i<5;i++){
    mor(tmp[i],mk[e][i]);
    if(!h.post[i]&&!empty(p[i],tmp[i])){bads++;goto next;}
   }
   cur=tmp;
   next:;
 }
 int soft=0,pen=0,req=0,hits=0;
 for(int pass=0;pass<1+!!(variant&2);pass++){
  for(int j=2;j<4;j++)for(int k=0;k<16;k++){
   if((k/4&&k%4)||(!pass&&!k)||(pass&&k))continue;
   u x=t[k]&~good(t[k],j-2);
   while(x){
    int w=64*k+countr_zero(x),e=5*w+j;x&=x-1;soft++;
    int z=k%4?0:1;
    for(int q=0;q<1+(!k);q++){
     int i=z^q,idx=proj[i][w],d=j-1;
     if(h.post[i]||(cur[i][d][idx/64]&bit(idx%64)))goto done;
     auto c=cur[i];c[d][idx/64]|=bit(idx%64);c[d][0]|=bit(idx%64);
     if(!empty(p[i],c)){hits++;continue;}
     bool first=true;
     for(auto &add:types[e][i]){
      auto b=cur[i];mor(b,add);
      if(empty(p[i],b)){
        cur[i]=b;req+=!first;goto done;
      }
      first=false;
     }
     if(!(variant&4))cur[i]=c;
    }
    pen++;
    done:;
   }
  }
 }
 return (bads*100+pen)*1000+soft+3*req+4*hits;
}
"""
s+=src[src.index('Fitness score('):]
s=s.replace(' .055*pen',' .078*pen').replace('+=.055*pen+.0007*soft','+=(variant&8?.10:.054)*pen+.0009*soft')
s=s.replace('.114;','.112;').replace('reps=atoi','reps=atoi').replace('nBad<=38','nBad<=28')
Path('port8.cpp').write_text(s)
