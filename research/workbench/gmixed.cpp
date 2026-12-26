vector<M> xweak;
int matchTwo(const State&b,const State&c){
    int count=0;
    for(auto x:xweak){
        if(x&~b.global)continue;
        int center=0;while(center<5&&df(x,center)!=x)center++;
        assert(center<5);
        State a({x,b.global,b.global});
        if(tri(a,b,c)!=2){
            // Here the two unfixed planes are only upper bounds and
            // need not be fully covered. Check directly on their grid.
        }
        mat h;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)h[i][j]=x&b.u[i]&c.u[j];
        M full=0;
        for(;;){
           bool alt=false;full=0;
           for(int i=0;i<3;i++)for(int j=0;j<3;j++){
              M &v=h[i][j];
              M y=h[(i+1)%3][j]|h[(i+2)%3][j];
              M z=h[i][(j+1)%3]|h[i][(j+2)%3];
              M u=deg(v,y,z); if(u!=v)alt=true;v=u;full|=u;
           }
           if(!alt)break;
        }
        if(full!=x)continue;
        bool possible=true;
        for(int j=0;j<5;j++)if(j!=center){
            int n=0,key=one(j)|one(center);
            for(auto &row:h)for(M m:row){
                int p=0;for(;m;m&=m-1)p|=one(countr_zero(m)&key);
                if(popcount(unsigned(p))==4)++n;
            }
            if(n<4)possible=false;
        }
        if(!possible)continue;
        cerr<<x;for(auto&f:{b,c})for(auto v:f.u)cerr<<" "<<v;cerr<<"\n";
        ++count;
    }
    return count;
}
