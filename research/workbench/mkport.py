from pathlib import Path
src=Path('strongseed.cpp').read_text()
s=src.replace('u reqA=0,reqB=0;','u reqA=0,reqB=0,def[E]={};int dead=0;').replace('reqA|=layers[k]&~la;','def[k]=layers[k]&~(la&lb);dead+=popcount(layers[k]&~(la|lb));reqA|=layers[k]&~la;')
s=s.replace('if(mode&16)h.val+=penalty*popcount(reqA&reqB);','h.val+=penalty*dead;')
s=s.replace(' return h;\n}\nvector<u> seeds;',r'''
 double keep=h.val;
 Fitness c{};
 u full=reqA|reqB;
 process<3>(&full,1,1,c,0);
 int rem=c.after[0];
 for(int j=0;j<3;j++){
  u d[E]={},g[E]={},z[E]={};
  for(int s=0;s<a*b;s++){
   u v=extract(def[s],j);
   d[s/b]|=v;
   g[s%b]|=v;
   for(int h=0;h<Q;h++)if(def[s]&prmask[j][h])z[s]|=bit(h);
  }
  process<2>(d,1,a,c,0);
  rem+=c.after[0];
  process<2>(g,1,b,c,0);
  rem+=c.after[0];
  process<1>(z,a,b,c,0);
  rem+=c.after[0];
 }
 h.val+=0.016*rem;
 if(mode&16)h.val+=0.04*c.val;
 h.ne=rem;h.used=dead;
 if(countall(layers,a*b)<32)h.val+=2.;
 return h;
}
vector<u> seeds;''')
s=s.replace('g.val==0&&g.used','g.val==0').replace('if(isgraph(q)&&q&&q!=r)','if((isgraph(q)||((mode&32)&&randn(6)==0))&&q&&q!=r)')
s=s.replace('double temp=.16*exp(-5.0*k/rounds);','double temp=((mode&64)?.28:.13)*exp(-4.5*k/rounds);')
Path('port.cpp').write_text(s)

