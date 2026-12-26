inline bool peel2(mat &k){
    for(;;){
        bool change=false;
        for(int i=0;i<3;i++){
            for(int j=0;j<3;j++){
                M u=k[i][j];
                M x=k[i][(j+1)%3]|k[i][(j+2)%3];
                M y=k[(i+1)%3][j]|k[(i+2)%3][j];
                M v=deg(u,x,y);
                if(u!=v){
                    if((u^v)&~(x&y))return false;
                    k[i][j]=v;change=true;
                }
            }
        }
        if(!change)return true;
    }
}
inline bool force2(const mat&k,int i,int j,const vector<M>&cells){
    M x=k[i][(j+1)%3]|k[i][(j+2)%3];
    M y=k[(i+1)%3][j]|k[(i+2)%3][j];
    M v=k[i][j];
    for(auto c:cells){
        if(!(c&v))return false;
        if(c&v&~(x&y))continue;
        mat h=k;h[i][j]&=~c;
        if(peel2(h))return false;
    }
    return true;
}
inline bool bad2(const mat&k){
    for(auto &cells:A.masks[2]){
        int pars[6]={0,1,2,3,4,5};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(force2(k,i,j,cells)){
            int a=pars[i],b=pars[j+3];
            if(a==b)return true;
            for(int &v:pars)if(v==a)v=b;
        }
    }
    return false;
}
