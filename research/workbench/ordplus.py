from pathlib import Path
src=Path('ordgrid.cpp').read_text()
i=src.index(' bool violates(');j=src.index(' struct Choice',i)
src=src[:i]+''' bool violates(Need *rs,int n,int pos,M add){
   int a=add&255,b=add>>8&255,c=add>>16;
   bool pure=sh[a|b|c][3];int x=sh[a][2],y=sh[b][2],z=sh[c][2];
   int u=x&y,v=x&z,w=y&z;
   if(!(pure||u||v||w))return false;
   int six=0,all=0;
   for(int i=0;i<n;i++)if(i!=pos){
      M r=rs[i].u;
      if(pure&&sh[(r|r>>8|r>>16)&255][3])return true;
      int X=sh[r&255][2],Y=sh[r>>8&255][2],Z=sh[r>>16][2];
      if((u&X&Y)||(v&X&Z)||(w&Y&Z))return true;
      int p=X&Y,q=X&Z,t=Y&Z;
      if(((u|v|w)&six&(p|q|t)))return true;
      six|=p|q|t;
   }
   return false;
 }
 // R at each edge is the subset of A giving both values of a bit.
 // With fewer than two labels the edge is absent from every 3-core.
 bool cube3(){
    if(n<4)return false;
    auto last=item[es[n-1].k].q;
    if(last<8)return false;
    for(int dir=0;dir<3;dir++){
       M f=(1u<<3|1u<<6|1u<<9)<<dir;
       if(!(last&f))continue;
       unsigned char setA[N];int m=0;
       for(int p=0;p<n;p++){
          M a=item[es[p].k].q&f;
          int s=(a&(1u<<(dir+3))?3:0)|(a&(1u<<(dir+6))?5:0)|(a&(1u<<(dir+9))?6:0);
          setA[p]=s;m+=bool(s);
       }
       if(m<4)continue;
       while(m>=4){
          int r1[N]{},c1[N]{},r2[N]{},c2[N]{};
          for(int p=0;p<n;p++)if(setA[p]){
             auto [r,c,k]=es[p];int a=setA[p];r2[r]|=r1[r]&a;c2[c]|=c1[c]&a;r1[r]|=a;c1[c]|=a;
          }
          bool changed=false;
          for(int p=0;p<n;p++)if(setA[p]){
             auto [r,c,k]=es[p];int a=setA[p]&r2[r]&c2[c];
             if(popcount(unsigned(a))<2)a=0,m--;
             if(a!=setA[p])setA[p]=a,changed=true;
          }
          if(!setA[n-1])break;
          if(!changed)return true;
       }
    }
    return false;
 }
''' +src[j:]
# Always test initial seed permanently, not relying on checking the last edge of a multiple seed.
src=src.replace('if(last<8)return false;','if(n>int(exc.size())&&last<8)return false;').replace('if(!(last&f))continue;', 'if(n>int(exc.size())&&!(last&f))continue;').replace('if(!setA[n-1])break;', 'if(n>int(exc.size())&&!setA[n-1])break;')
src=src.replace('if(!possible())return false;', 'if(!possible()||cube3())return false;')
Path('ordplus.cpp').write_text(src)
