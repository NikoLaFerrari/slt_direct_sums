from pathlib import Path
src=Path('ordplus.cpp').read_text()
src=src.replace('int cap=41;', '''int cap=41,nrow=3,ncol=3,cr=1,ccol=1;
Layer pay(Layer o,bool xr,bool xc){
 if(xr&&xc)o.d=o.u,o.t=0;
 else if(xr||xc)o.t=o.u&~o.d;
 return o;
}
Layer bill(Layer o,int i,int j){return pay(o,i>=cr,j>=ccol);}
''')
src=src.replace('Need add(Need s,int k){','Need add(Need s,int k,bool force){').replace('(l.d&~s.u)', '((force?l.u:l.d)&~s.u)')
src=src.replace('int nr=0,nc=0','int nr=cr,nc=ccol')
src=src.replace('need=need.add(item[k]);','need=need.add(bill(item[k],i,j));')
src=src.replace('need.add(item[k]).bound()', 'need.add(bill(item[k],r,c)).bound()').replace('need.add(o).bound()','need.add(bill(o,r,c)).bound()')
src=src.replace('add(row[r],k)', 'add(row[r],k,c>=ccol)').replace('add(col[c],k)','add(col[c],k,r>=cr)')
src=src.replace('if(cap==3)for(int z=0;z<3;z++){rc+=x[r][z]!=0;cc+=x[z][c]!=0;}','for(int z=0;z<ncol;z++)rc+=x[r][z]!=0; for(int z=0;z<nrow;z++)cc+=x[z][c]!=0;')
src=src.replace('if(rc==2&&((row[r].d&~o.u)||(o.d&~row[r].u)))','if(rc==ncol-1&&((row[r].d&~o.u)||((c>=ccol?o.u:o.d)&~row[r].u)))')
src=src.replace('if(cc==2&&((col[c].d&~o.u)||(o.d&~col[c].u)))','if(cc==nrow-1&&((col[c].d&~o.u)||((r>=cr?o.u:o.d)&~col[c].u)))')
src=src.replace('if(cap==3&&n>=8)', 'if(n>=nrow*ncol-1)').replace('if(n==9&&need.u1)', 'if(n==nrow*ncol&&need.u1)')
src=src.replace('r>=cap||c>=cap','r>=nrow||c>=ncol')
src=src.replace('listsub(plane,0);vector<Layer> data;swap(data,item);prices.build(plane,data);', '''nrow=cap/10;ncol=cap%10;cr=nrow==3;ccol=ncol==3;
 listsub(plane,0);vector<Layer> data;swap(data,item);
 vector<Layer> v;for(auto l:data)v.push_back(pay(l,!cr,!ccol));
 prices.build(plane,v);''')
src=src.replace('.add(l).bound()', '.add(pay(l,!cr,!ccol)).bound()')
src=src.replace('auto ps=parts(exc.size());','''auto ps=parts(exc.size()+cr),qs=parts(exc.size()+ccol);
 if(cr)for(auto &p:ps)p.erase(p.begin());
 if(ccol)for(auto &q:qs)q.erase(q.begin());''')
src=src.replace('for(auto &p:ps)for(auto &q:ps){','for(auto &p:ps)for(auto &q:qs){')
src=src.replace('q<p||*max_element(p.begin(),p.end())>=cap||*max_element(q.begin(),q.end())>=cap','(nrow==ncol&&q<p)||*max_element(p.begin(),p.end())>=nrow||*max_element(q.begin(),q.end())>=ncol')
Path('ordlim.cpp').write_text(src)
