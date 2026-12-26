from pathlib import Path
src=Path('repair2.cpp').read_text()
pro=r'''
using Masks=array<array<Four,4>,5>;
Masks mk[5120];
bool allowed[5120];
void prep(){
 for(int e=0;e<5120;e++){
   int w=e/5,j=e%5;
   if(!test(can,w))continue;
   if(j<2&&w/stepA[j]%4==0)continue;
   allowed[e]=true;
   // At positions except j, keep the label of w fixed.
   // At ordinary positions additionally keep zero fixed.
   for(int i=0;i<5;i++){
     if(i!=j){
       // Missing i. Assign a toggle only at j.
       int q=proj[i][w],k=j-(i<j);int d=stepA[k+1];
       for(int r=0;r<4;r++){
        int p=q-q/d%4*d+r*d;if(j<2&&!r)continue;
        int other=1-j; // when j is a tag, both zeros may matter
        int u[4]={p,p,p,p};
        if(j!=0&&i!=0)u[1]=u[3]=p%64;
        if(j!=1&&i!=1){
          int d0=i?16:64;
          for(int l=2;l<4;l++)u[l]-=(u[l]/d0%4)*d0;
        }
        for(int z:u)mk[e][i][k][z/64]|=bit(z%64);
       }
     }
     else {
       // Missing j. All 4 labels except one must be fixed.
       for(int p=0;p<256;p++){
        int free=-1;
        for(int v=0;v<4;v++){
          int t=v+(v>=i),q=stepA[v+1],x=p/q%4;
          if(x==w/stepA[t]%4||(t<2&&x==0))continue;
          if(free!=-1){free=-2;break;}
          free=v;
        }
        if(free>=0)mk[e][i][free][p/64]|=bit(p%64);
       }
     }
   }
 }
}
bool empty(Four p,const array<Four,4>&M){
 for(;;){
   u y=twice(p.data(),1);bool go=false,live=false;
   for(int z=0;z<4;z++){
     u x=p[z]&(y|M[0][z]);
     if(x)for(int j=0;j<3;j++)x&=good(x,j)|M[j+1][z];
     live|=x!=0;
     if(p[z]!=x){go=true;p[z]=x;}
   }
   if(!go)return !live;
 }
}
int blocked[5500];
int assign(const Four* p,int n,const Fitness& h){
 Masks masks{};
 int ans=n;
 for(int k=0;k<n;k++){
   blocked[k]=1;int e=badlist[k];if(!allowed[e])continue;
   Masks v=masks;
   bool ok=true;
   for(int i=0;i<5;i++)if(!h.post[i]){
     for(int d=0;d<4;d++)for(int x=0;x<4;x++)v[i][d][x]|=mk[e][i][d][x];
     if(!empty(p[i],v[i])){ok=false;break;}
   }
   if(ok){masks=v;ans--;blocked[k]=0;}
 }
 return ans;
}
'''
src=src.replace('Fitness score(const State&t){',pro+'\nFitness score(const State&t){\n Four all[5];')
src=src.replace('judge(p,h,1);judge(q,h,0);','all[1]=p;all[0]=q;judge(p,h,1);judge(q,h,0);').replace('judge(p,h,j+2);','all[j+2]=p;judge(p,h,j+2);')
src=src.replace(' return h;\n}\nbool fix',''' if(h.nBad<=25&&h.ok>=3) {
     int k=assign(all,h.nBad,h);
     h.val-=(h.nBad-k)*.099;
     h.nBad=k;
 }
 return h;
}
bool fix''')
src=src.replace('rounds=atoi(argv[5]);init();','rounds=atoi(argv[5]);init();prep();')
src=src.replace('int lim=randn(15)?20+randn(60):randn(6);','int lim=randn(4)?20+randn(60):randn(6);')
src=src.replace('if(g.ok==5&&g.nBad==0&&g.N)return 0;', 'if(g.ok==5&&g.nBad==0&&g.N){cerr<<"real bad "<<bad(w)<<endl;return 0;}')
Path('repair3.cpp').write_text(src)
