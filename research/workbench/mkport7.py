from pathlib import Path
src=Path('portanneal.cpp').read_text()
s=src[:src.index('Fitness score(')]
s+=r"""
int variant=0;
array<Four,4> mk2[5120][2];
void prepare2(){
 for(int e=0;e<5120;e++){
   int w=e/5,j=e%5;
   if(!test(can,w)||j<2||j==4)continue;
   for(int i=0;i<2;i++){
    if(w/stepA[i]%4)continue;
    int m=proj[i][w];
    mk2[e][i][j-1][m/64]|=bit(m%64);
    if(variant>0){
     int l=m%64;
     if(variant>1)for(int k=0;k<4;k++)mk2[e][i][j-1][k]|=mk[e][i][j-1][k];
     else mk2[e][i][j-1][0]|=bit(l);
    }
   }
 }
}
int switches(const State&t,const Four*p,int n,const Fitness&h){
 Masks cur{};int bads=0;
 for(int k=0;k<n;k++){
   int e=badlist[k];Masks tmp=cur;
   for(int i=0;i<5;i++){
    for(int d=0;d<4;d++)for(int x=0;x<4;x++)tmp[i][d][x]|=mk[e][i][d][x];
    if(!h.post[i]&&!empty(p[i],tmp[i])){bads++;goto next;}
   }
   cur=tmp;
   next:;
 }
 int soft=0,pen=0;
 for(int pass=0;pass<2;pass++){
  for(int j=2;j<4;j++)for(int k=0;k<16;k++){
    if((k/4&&k%4)||(!pass&&!k)||(pass&&k))continue;
    u x=t[k]&~good(t[k],j-2);
    while(x){
     int w=64*k+countr_zero(x),e=5*w+j;x&=x-1;soft++;
     int z=k%4?0:1;
     for(int q=0;q<1+(!k);q++){
       int i=z^q;auto a=cur[i];
       for(int r=0;r<4;r++)a[j-1][r]|=mk2[e][i][j-1][r];
       if(h.post[i]||empty(p[i],a)){cur[i]=a;goto done;}
     }
     pen++;
     done:;
    }
  }
 }
 return (bads*100+pen)*1000+soft;
}
"""
s+=src[src.index('Fitness score('):]
i=s.index(' if(h.nBad<=38')
j=s.index(' return h;',i)
s=s[:i]+r""" if(h.nBad<=38&&h.ok>=3) {
     int k=switches(t,all,h.nBad,h);
     int hard=k/100000,pen=k/1000%100,soft=k%1000;
     h.val-=(h.nBad-hard)*.114;
     h.val+=.055*pen+.0007*soft;
     h.nBad=hard+pen;
 }else h.val+=.16;
 if(h.ok<5)h.val+=.18*(5-h.ok);
"""+s[j:]
s=s.replace('init();prep();setup();','init();prep();setup();variant=atoi(argv[6]);prepare2();').replace('if(argc>6)while','if(argc>7)while')
s=s.replace('r%5==1?.041:r%5==2?.098:.17','r%5==1?.052:r%5==2?.112:.216')
Path('port7.cpp').write_text(s)

