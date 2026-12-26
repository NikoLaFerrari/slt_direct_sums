inline M deg5(M u,M x,M y,M z){
    M a=0,b=0,c=0,d=0,e=0;
    for(int i=0;i<5;i++){
        M m=df(u,i);e|=d&m;d|=c&m;c|=b&m;b|=a&m;a|=m;
    }
    return u&(e|(d&(x|y|z))|(c&((x&y)|(x&z)|(y&z)))|(b&x&y&z));
}
int tri(const State&a,const State&b,const State&c, bool report=false){
    M once=a.priv|b.priv|c.priv;
    M twice=(a.priv&b.priv)|(a.priv&c.priv)|(b.priv&c.priv);
    M thrice=a.priv&b.priv&c.priv;
    if((once&(a.b2|b.b2|c.b2))|(twice&(a.b3|b.b3|c.b3))|(thrice&(a.b4|b.b4|c.b4)))return 0;
    M T[3][3][3];
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++)T[i][j][l]=a.u[i]&b.u[j]&c.u[l];
    while(true){
        S av{},bv{},cv{};
        bool change=false;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++){
            M &m=T[i][j][l];
            M x=T[(i+1)%3][j][l]|T[(i+2)%3][j][l],y=T[i][(j+1)%3][l]|T[i][(j+2)%3][l],z=T[i][j][(l+1)%3]|T[i][j][(l+2)%3];
            M f=deg5(m,x,y,z);
            if(f!=m)change=true;
            m=f;av[i]|=f;bv[j]|=f;cv[l]|=f;
        }
        if(av!=a.u || bv!=b.u ||cv!=c.u)return 1;
        if(!change)break;
    }
    if(report){for(auto x:{a,b,c})for(M v:x.u)cerr<<v<<" ";cerr<<endl;}
    return 2;
}
