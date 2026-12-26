from pathlib import Path
src=Path('cost33.cpp').read_text().replace('M ban=banned(r,c);','''
        int rc=0,cc=0;for(int z=0;z<3;z++){rc+=x[r][z]!=0;cc+=x[z][c]!=0;}
        M ban=banned(r,c);''').replace('tries++;if(need.add(o)', '''
            if(rc==2&&((row[r].d&~o.u)||(o.d&~row[r].u)))continue;
            if(cc==2&&((col[c].d&~o.u)||(o.d&~col[c].u)))continue;
            tries++;if(need.add(o)''')
src=src.replace('if(!possible())return false;', '''if(!possible())return false;
    if(n>=8){
       if(n==9&&need.u1)return false;
       // With one edge left, its maximum useful contribution at a word
       // of degree at most 3 or 2 in U is only two or one, respectively.
       for(M g=need.u2;g;g&=g-1){int w=countr_zero(g);int d=0;
         for(int z=0;z<5;z++)d+=(plane>>(w^(1<<z)))&1;
         if(d==2||(d==3&&(need.u3>>w&1)))return false;
       }
    }''')
Path('costsmall.cpp').write_text(src)
