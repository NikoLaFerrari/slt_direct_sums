from pathlib import Path
src=Path('seedlift.cpp').read_text()
s=src.replace('int a,b,nn;','int a,b,nn;int mode=0; double penalty=.15; u small=0,pairs=0,allpos=0;')
s=s.replace('u pool[E]={},p[E]={};',r'''
 u reqA=0,reqB=0;
 for(int k=0;k<a*b;k++){
   u la=0,lb=0;
   for(int i=0;i<a;i++)if(i!=k/b)la|=layers[i*b+k%b];
   for(int i=0;i<b;i++)if(i!=k%b)lb|=layers[(k/b)*b+i];
   reqA|=layers[k]&~la;
   reqB|=layers[k]&~lb;
 }
 if(mode&1)h.val+=penalty*popcount(reqA&reqB&pairs);
 if(mode&16)h.val+=penalty*popcount(reqA&reqB);
 u pool[E]={},p[E]={};''')
s=s.replace(' process<3>(pool,1,a,h,0);',r'''
 if(mode&2){for(int i=0;i<a;i++)pool[i]|=small;for(int i=0;i<b;i++)p[i]|=small;}
 if(mode&4){for(int i=0;i<a;i++)pool[i]|=1;for(int i=0;i<b;i++)p[i]|=1;}
 if(mode&8){for(int i=0;i<a;i++)pool[i]|=reqA&reqB&pairs;for(int i=0;i<b;i++)p[i]|=reqA&reqB&pairs;}
 process<3>(pool,1,a,h,0);''')
s=s.replace('int s=x*sq+y*Q+z;',r'''int s=x*sq+y*Q+z;
  int nz=(x!=0)+(y!=0)+(z!=0);
  (nz<2?small:nz==2?pairs:allpos)|=bit(s);''')
s=s.replace('init();','init();mode=atoi(argv[6]);penalty=atof(argv[7]);')
s=s.replace('if(g.ok==5&&g.used)','if(g.val==0&&g.used)')
s=s.replace('if(i%3==2)v=bc;else','if(i%3==2)v=bc;else')
s=s.replace('Config bc{};Fitness best{};best.val=1e8;',r'''Config bc{};Fitness best{};best.val=1e8;
 if(argc>8){int id;u mask;while(cin>>id>>mask)for(int j=0;j<nn;j++)if(ids[j]==id)bc[j]=mask;
 best=score(bc);dump(bc,best,-1);}
 ''').replace('if(i%3==2)v=bc','if(i%3==2||(argc>8&&i%3==0))v=bc')
Path('strongseed.cpp').write_text(s)
