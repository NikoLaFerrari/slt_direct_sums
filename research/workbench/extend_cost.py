from pathlib import Path
src=Path('costplane.cpp').read_text()
a=src.index(' if(!forced.size())')
b=src.index('    int idx=k++;',a)
src=src[:a]+''' vector<vector<int>> starts;
 if(!forced.empty())starts.emplace_back(forced.begin(),forced.end());
 else{
    vector<int> best;
    int opt=1000000000;
    for(M m=plane;m;m&=m-1){
        int i=countr_zero(m),n=0;
        for(int j=0;j<5;j++)n+=(plane>>(i^(1<<j)))&1;
        if(n>3)continue;
        for(M g=1;g<32;g++){
            if(popcount(g)!=n)continue;
            vector<int> stage;
            int price=0;
            for(int k:by[i]){
                M z=0;
                for(M s=item[k].u;s;s&=s-1)z|=1u<<(countr_zero(s)&g);
                if(popcount(z)==1<<n)continue;
                stage.push_back(k);
                price+=(1<<(13-item[k].w));
            }
            if(price<opt){opt=price;best=stage;}
        }
    }
    if(opt==1000000000){cout<<"NO FORCE "<<plane<<endl;return 0;}
    assert(!best.empty());for(auto k:best)starts.push_back({k});
 }
 cerr<<"forced "<<forced.size()<<" items "<<item.size()<<" start "<<starts.size()<<endl;
 int k=0; long long nodes=0,tries=0;
 for(auto &seed:starts){
 exc=seed;
 int init=0;for(int z:exc)init+=item[z].w;if(init>w)continue;
 auto ps=parts(exc.size());
 for(auto &p:ps)for(auto &q:ps){
    if(q<p)continue;
    set<pair<int,int>> pairs;
    for(int i=0;i<int(exc.size());i++)pairs.insert({p[i],q[i]});
    if(pairs.size()!=exc.size())continue;
'''+src[b:]
src=src.replace(' cout<<"NONE "', ' }\\n cout<<"NONE "')
Path('costwide.cpp').write_text(src)
s=Path('coste.py').read_text().replace("l.startswith('1 ') and int(l.split()[1])!=255","l.startswith(sys.argv[5]+' ')")
Path('costw.py').write_text(s)
