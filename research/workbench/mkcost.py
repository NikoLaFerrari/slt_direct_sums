from pathlib import Path
src=Path('pentcost.cpp').read_text().replace('unordered_map<M,int> tab;', 'unordered_map<uint64_t,int> tab;').replace('M key=u<<16|d;','uint64_t key=uint64_t(u)<<32|d;')
src=src.replace('array<int,5> exc;','vector<int> exc;\nM plane=0;\nvector<M> triples;\nint triple_shattered(M s,M g){int a=0;for(;s;s&=s-1)a|=1u<<(countr_zero(s)&g);return popcount(unsigned(a))==8;}\n')
src=src.replace('by[16]','by[32]').replace('Part=array<int,5>', 'Part=vector<int>')
src=src.replace('struct Choice {','''bool violates(Need *rs,int n,int pos,M add){
    for(auto g:triples){
        if(!triple_shattered(add,g))continue;
        for(int i=0;i<n;i++)if(i!=pos&&triple_shattered(rs[i].u,g))return true;
    }
    return false;
 }
 struct Choice {''')
src=src.replace('out.push_back({r,c,k,a,b});','''if(violates(row,nr,r,a.u)||violates(col,nc,c,b.u))continue;
            out.push_back({r,c,k,a,b});''')
src=src.replace('for(int i=0;i<5;i++){','for(int i=0;i<int(exc.size());i++){')
src=src.replace('put(r,c,k,add(row[r],k),add(col[c],k));','''Need a=add(row[r],k),b=add(col[c],k);
        if(violates(row,nr,r,a.u)||violates(col,nc,c,b.u))return false;
        put(r,c,k,a,b);''')
src=src[:src.index('int main(')]
src+=r'''
vector<Part> parts(int n){
 if(!n)return {{}};
 vector<Part> ps;
 for(auto p:parts(n-1)){
    int hi=0;
    for(int x:p)hi=max(hi,x+1);
    for(int j=0;j<=hi;j++){
       p.push_back(j);ps.push_back(p);p.pop_back();
    }
 }
 return ps;
}
int main(int argc,char **argv){
 plane=stoul(argv[1]);
 int w=atoi(argv[2]);
 vector<Layer> data;
 for(M g=1;g<32;g++)if(popcount(g)==3&&triple_shattered(plane,g))triples.push_back(g);
 for(M s=plane;s;s=(s-1)&plane){
    M d=0,t=0;bool ok=true;
    for(M m=s;m;m&=m-1){
        int i=countr_zero(m),n=0;
        for(int j=0;j<5;j++)n+=(s>>(i^(1<<j)))&1;
        if(n<2){ok=false;break;}
        if(n==2)d|=1u<<i;
        if(n==3)t|=1u<<i;
    }
    if(!ok)continue;
    int j=0;M q=0;
    for(M g=1;g<32;g++)if(popcount(g)==2){
        M a=0;for(M m=s;m;m&=m-1)a|=1u<<(countr_zero(m)&g);
        if(popcount(a)==4)q|=1u<<j;
        ++j;
    }
    assert(q);
    data.push_back({s,d,t,q,popcount(q)});
 }
 sort(data.begin(),data.end(),[](auto a,auto b){return tie(a.w,a.u)<tie(b.w,b.u);});
 item=data;
 set<int> forced;
 for(int k=0;k<int(item.size());k++)for(M z=item[k].u;z;z&=z-1)by[countr_zero(z)].push_back(k);
 for(M m=plane;m;m&=m-1){
    int i=countr_zero(m),n=0;
    for(int j=0;j<5;j++)n+=(plane>>(i^(1<<j)))&1;
    if(n==2){
        for(int j=0;j<10;j++){
            int y=-1;
            for(int k:by[i])if(!(item[k].q>>j&1)){if(y>=0){y=-2;break;}y=k;}
            assert(y!=-1);
            if(y>=0)forced.insert(y);
        }
    }
 }
 if(!forced.size()){cout<<"NO FORCE "<<plane<<endl;return 0;}
 exc.assign(forced.begin(),forced.end());
 cerr<<"forced "<<exc.size()<<" items "<<item.size()<<endl;
 auto ps=parts(exc.size());
 int k=0; long long nodes=0,tries=0;
 for(auto &p:ps)for(auto &q:ps){
    if(q<p)continue;
    set<pair<int,int>> pairs;
    for(int i=0;i<int(exc.size());i++)pairs.insert({p[i],q[i]});
    if(pairs.size()!=exc.size())continue;
    int idx=k++;
    if(argc>4&&idx%atoi(argv[4])!=atoi(argv[3]))continue;
    Grid grid;bool good=grid.solve(p,q,w);
    if(grid.nodes>1||good){
       cerr<<idx<<" ";for(int z:p)cerr<<z;cerr<<" ";for(int z:q)cerr<<z;
       cerr<<" "<<grid.nodes<<" "<<grid.tries<<" "<<tab.size()<<endl;
    }
    nodes+=grid.nodes;tries+=grid.tries;
    if(good)return 0;
 }
 cout<<"NONE "<<plane<<" "<<w<<" "<<nodes<<" "<<tries<<" "<<tab.size()<<endl;
}
'''
src=src.replace('cout<<x[i][j]<<" ";','cout<<(x[i][j]?item[x[i][j]-1].u:0)<<" ";')
Path('costplane.cpp').write_text(src)
