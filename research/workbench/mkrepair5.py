from pathlib import Path
src=Path('repair4.cpp').read_text()
src=src.replace('h.val-=(h.nBad-k)*.099;', '''int badraw=h.nBad;
     h.val-=(h.nBad-k)*.113;
     for(int s=0;s<badraw;s++)if(blocked[s]){
       if(badlist[s]%5<2)h.val+=.013;
     }''')
src=src.replace('State best{}; Fitness bf{};bf.val=1e5;', 'State best=start; Fitness bf{};bf.val=1e5;int total=0;')
src=src.replace('r%5==1?best:r%3==0&&sizeOf(start)?start:initial()','r%4==0&&sizeOf(start)?start:r%7==6?initial():best')
src=src.replace('  Fitness f=score(v);','  Fitness f=score(v);int tbest=8;')
src=src.replace('Fitness g=score(w);','''Fitness g=score(w);
   if(g.ok==5&&g.nBad>0&&g.nBad<=min(3,tbest) && total<2000 &&randn(900)==0){dump(w,g,r,k);total++;tbest=g.nBad;}''')
src=src.replace('double temp=(r%5==1?.047:.14)*exp(-4.3*k/rounds);','double temp=(r%4==2?.032:r%4==1?.069:.095)*exp(-3.2*k/rounds);')
Path('repair5.cpp').write_text(src)
