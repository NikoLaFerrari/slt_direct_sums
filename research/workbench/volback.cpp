// Use all column permutations and sorted rows for fast pair lookup.
struct PairIndex {
    unordered_set<Bits> keys[8][8];
    static Bits code(int m,Mask* rows) {
        for(int i=1;i<m;i++){
            int p=i;Mask x=rows[i];
            while(p&&x<rows[p-1]){rows[p]=rows[p-1];--p;}
            rows[p]=x;
        }
        Bits r=0;
        for(int i=0;i<m;i++)r=r*128+rows[i];
        return r;
    }
    void add(int m,int n,const Mask* rows){
        int p[7]={0,1,2,3,4,5,6};
        do{
            Mask a[7]={};
            for(int i=0;i<m;i++)for(Mask h=rows[i];h;h&=h-1)a[i]|=bit(p[first(h)]);
            keys[m][n].insert(code(m,a));
        }while(next_permutation(p,p+n));
    }
} indexer;

struct Pair {
    int m,n;
    Mask row[7];
};
struct Layer {
    Mask edges,x,y;
    int size,excess_x,excess_y;
};
struct Search {
    int m,n,l,k;
    int a[15],b[15],order[7];
    Mask at_a[7],at_b[7];
    vector<Layer> layers;
    vector<int> supersets[1<<15];
    void init(const Pair& g){
        l=0;m=g.m;n=g.n;
        fill(at_a,at_a+m,0);fill(at_b,at_b+n,0);
        for(int i=0;i<m;i++)for(Mask h=g.row[i];h;h&=h-1){
            int j=first(h);
            assert(l<15&&j<n);
            at_a[i]|=bit(l);at_b[j]|=bit(l);
            a[l]=i;b[l]=j;l++;
        }
        assert(l>=10);
    }
    Mask incident(Mask e,const Mask* at,int q) const {
        Mask used=0;
        for(int j=0;j<q;j++){
            Mask t=at[j]&e;
            if(card(t)==1)return 0;
            if(t)used|=bit(j);
        }
        return used;
    }
    void prepare(){
        layers.clear();
        for(Mask i=0;i<bit(l);i++)supersets[i].clear();
        for(Mask e=1;e<bit(l);e++){
            int r=card(e);
            if(r<4||r>31-4*(k-1))continue;
            Mask x=incident(e,at_a,m),y=incident(e,at_b,n);
            if(!x||!y)continue;
            layers.push_back({e,x,y,r,r-2*card(x),r-2*card(y)});
        }
        sort(layers.begin(),layers.end(),[](auto u,auto v){
            return u.size<v.size||(u.size==v.size&&u.edges<v.edges);
        });
        for(int j=0;j<(int)layers.size();j++){
            Mask e=layers[j].edges;
            for(Mask h=e;;h=(h-1)&e){
                supersets[h].push_back(j);if(!h)break;
            }
        }
    }
    void accept(){
        ++candidates;
        Mask u[7],v[7];
        for(int i=0;i<k;i++){auto r=layers[order[i]];u[i]=r.x;v[i]=r.y;}
        if(!indexer.keys[k][m].contains(indexer.code(k,u)))return;
        if(!indexer.keys[k][n].contains(indexer.code(k,v)))return;
        ++compatible;
        triple.init(m,n,k);
        for(int i=0;i<k;i++)for(Mask h=layers[order[i]].edges;h;h&=h-1){
            int p=first(h);
            triple.add(a[p],b[p],i);
        }
        triple.process();
    }
    // Each projection of size p contributes N-2p excess incidences.
    // The base pair has minimum size l, so all three excesses are at most 31-2l.
    void choose(int left,int start,Mask absent,Mask once,int size,int extra,int dx,int dy){
        if(left==1&&absent)return;
        Mask required=left==1?once:left==2?absent:0;
        auto& choices=supersets[required];
        for(auto pos=lower_bound(choices.begin(),choices.end(),start);pos!=choices.end();++pos){
            int j=*pos;
            auto v=layers[j];
            if(size+left*v.size>=32)break;
            int x=dx+v.excess_x,y=dy+v.excess_y;
            int e=extra+card(v.edges&~(absent|once));
            if(2*l+max({x,y,e})>=32)continue;
            order[k-left]=j;
            if(left==1){
                if(size+v.size-max(x,y)>=2*l)accept();
            }else{
                Mask seen_once=(once&~v.edges)|(absent&v.edges);
                choose(left-1,j,absent&~v.edges,seen_once,size+v.size,e,x,y);
            }
        }
    }
    void run(const Pair& g){
        init(g);
        for(k=4;k<=7;k++){
            prepare();
            choose(k,0,low(l),0,0,0,0,0);
        }
    }
} searcher;

int main(){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    vector<Pair> graphs;
    Pair g{};
    while(cin>>g.m>>g.n){
        assert(4<=g.m&&g.m<=g.n&&g.n<=7);
        Mask transpose[7]={};
        for(int i=0;i<g.m;i++){
            if(!(cin>>g.row[i]))return 2;
            assert(g.row[i]<bit(g.n));
            for(Mask u=g.row[i];u;u&=u-1)transpose[first(u)]|=bit(i);
        }
        indexer.add(g.m,g.n,g.row);
        indexer.add(g.n,g.m,transpose);
        graphs.push_back(g);
    }
    if(!cin.eof()||graphs.empty())return 2;
    cerr<<"Pair representatives "<<graphs.size()<<"\nTables";
    for(int q=4;q<=7;q++){alph[q].init(q);cerr<<" "<<alph[q].tables.size();}
    cerr<<endl;
    for(const auto& graph:graphs)searcher.run(graph);
    cerr<<"Layer multisets "<<candidates<<"\nCompatible pairs "<<compatible
        <<"\nBlock check "<<blocked<<"\nLocal domains "<<filtered
        <<"\nAssigned after ranks "<<assigned<<"\nT and A records "<<projections<<" "<<solutions<<endl;
    cout<<"END "<<projections<<" "<<solutions<<"\n";
}

