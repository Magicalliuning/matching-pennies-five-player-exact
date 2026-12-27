/* Exact normalized product screen. Inputs from sparsegen.py.
 * All table entries are dyadic integers. The additional scalar bounds
 * are rounded outwards to multiples of 1/2^20. No floating point. */
typedef unsigned long long U;
typedef unsigned __int128 W;
extern int printf(const char*,...);
extern int scanf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void abort(void);
enum{Q=1<<20,MAXD=55,N=4096};
typedef struct {U h,t;} Pair;
typedef struct {U p,q;} Rat;
static Pair grid[MAXD+1][N];
static U cut[12],left[12],role[12],nodes,limit,leaves[10],unresolved;
static int dim,n,base,cap,depth,brief;
static U den0;
static unsigned tlow[Q+1],thigh[Q+1];
static inline U min(U a,U b){return a<b?a:b;}
static inline U max(U a,U b){return a>b?a:b;}
static inline U down(W a,W b){if(!b)abort();return a/b;}
static inline U up(W a,W b){if(!b)abort();return (a+b-1)/b;}
static inline int lt(Rat a,Rat b){return (W)a.p*b.q<(W)b.p*a.q;}
static inline void add(Rat *l,Rat *h,U a,U b){
    if(!b)return;
    Rat x={a,b};
    if(lt(x,*l))*l=x;
    if(lt(*h,x))*h=x;
}
static inline U lf(Rat x){return down((W)Q*x.p,x.q);}
static inline U uf(Rat x){return up((W)Q*x.p,x.q);}
static inline U dsc(U z,int d){return d>=20?z>>(d-20):z<<(20-d);}
static inline U usc(U z,int d){return d>20?(z+(1ULL<<(d-20))-1)>>(d-20):z<<(20-d);}
static void init(void){
    U x=0,y=0;
    for(U r=0;r<=Q;r++){
        while(x<Q&&(x+1)*(x+1)<=r*Q)x++;
        while(y<Q&&y*y*(Q+r)<r*Q*(Q+y))y++;
        tlow[r]=x;thigh[r]=y;
    }
}
static inline U lam(U c,U t,int over){
    if(c*t==(U)Q*Q)return Q;
    U x=c*t*(2*Q-c-t),y=(U)Q*Q-c*t;
    return over?(x+y-1)/y:x/y;
}
static inline U wing(U t,U x){
    /* scaled W at most 4 t x(1-x)/(2-t), x=c t(2-t) */
    return up(4*t*x*(Q-x),Q*(2*Q-t));
}
static inline void update(U *a,U *b,U low,U high,int flip){
    if(flip){*a=max(*a,Q-high);*b=min(*b,Q-low);}
    else{*a=max(*a,low);*b=min(*b,high);}
}
static inline int below(U h,U t,U w){
    return (W)den0*h*t*w<(W)19321*Q*Q*Q;
}
static int screen(Pair *a,int d,int *best){
    const U L=1ULL<<d,qq=(U)Q*Q;
    U h=usc(a[n-1].h,d),t=usc(a[0].t,d);
    if(below(h,t,Q))return 1;
    U la=0,lb=Q,weight=Q;
    U minbase=0,minother=0,maxbase=L,maxother=L;
    U score=0;
    *best=0;
    for(int k=0;k<dim;k++){
        U bit=1u<<k,den=1ULL<<cut[k];
        U p=left[k],q=den-p;
        U dh=a[n-1].h-a[n-1-bit].h,dt=a[0].t-a[bit].t;
        U term=usc(dh+dt,d)*5+(Q>>min(cut[k],20));
        if(k>=base)term+=Q>>min(cut[k],20);
        if(term>score){score=term;*best=k;}
        if(k>=base)continue;
        if(role[k]==1){
            U hi=a[0].t+p*dt;
            U lo=a[n-1].t+(p+1)*(a[n-1-bit].t-a[n-1].t);
            minbase=max(minbase,lo);maxbase=min(maxbase,hi);
            if(minbase>maxbase)return 2;
            lb=min(lb,usc((p+1)<<(d-cut[k]),d));
        }
        if(role[k]==2){
            U hi=a[n-1].h+(q-1)*dh;
            U lo=a[0].h+q*(a[bit].h-a[0].h);
            minother=max(minother,lo);maxother=min(maxother,hi);
            if(minother>maxother)return 2;
            la=max(la,dsc(p<<(d-cut[k]),d));
        }
    }
    if(la>lb)return 2;
    for(int k=base;k<dim;k++){
        int bit=1<<k,flip=role[k]==4||role[k]==6;
        U den=1ULL<<cut[k],p=flip?den-1-left[k]:left[k];
        /* u=R/L in the notation for a petal; coordinate 1-u for B. */
        U lower=dsc(p<<(d-cut[k]),d);
        U upper=usc((p+1)<<(d-cut[k]),d);
        U tl=tlow[lower],th=thigh[upper];
        if(role[k]>=5)th=min(th,(2*Q+2)/3);
        if(tl>th)return 3;
        Rat lo={1,1},hi={0,1};
        for(int i=0;i<n;i+=2*bit)for(int j=i;j<i+bit;j++){
            U v0=flip?a[j+bit].h:a[j].t;
            U v1=flip?a[j].h:a[j+bit].t;
            U diff=v0-v1;
            add(&lo,&hi,diff*den,v0+p*diff);
        }
        if(lt(hi,lo))return 3;
        U pl=lf(lo),ph=uf(hi);
        U cl=pl*tl/Q,ch=up(ph*th,Q);
        update(&la,&lb,lam(cl,tl,0),min(ph,lam(ch,th,1)),flip);
        if(la>lb)return 3;
        U yl=cl*tl*(2*Q-tl)/qq,yh=up(ch*th*(2*Q-th),qq);
        U yw=min(yh,max(yl,Q/2));
        weight=up(weight*wing(th,yw),Q);
        if(below(h,t,weight))return 4;
    }
    U hlo=max(dsc(a[0].h,d),down((W)19321*Q*Q*Q,(W)den0*t*weight));
    U tlo=max(dsc(a[n-1].t,d),down((W)19321*Q*Q*Q,(W)den0*h*weight));
    /* After the even complement has been replaced with independent pairs,
       H_C>T_C forces lambda <= 1/2 and lambda >= T_C/(T_C+H_C).
       Equality of H_C,T_C is allowed, in particular when C is all players.
       This optional cut is used only when there are no petals. */
    if(base==dim){
        if(hlo>t){
            lb=min(lb,Q/2);
            la=max(la,down((W)Q*tlo,h+tlo));
        }
        if(tlo>h){
            la=max(la,Q/2);
            lb=min(lb,up((W)Q*t,t+hlo));
        }
    }
    if(maxbase<L){
        if(!maxbase)return 5;
        lb=min(lb,Q-min(Q,down((W)tlo*L,maxbase)));
    }
    if(maxother<L){
        if(!maxother)return 5;
        la=max(la,down((W)hlo*L,maxother));
    }
    if(la>lb)return 5;
    /* Linear support bound on the product in the scaled (H,T) plane. */
    U aa[2]={t+tlo,t-dsc(a[n-1].t,d)},bb[2]={h+hlo,h-dsc(a[0].h,d)};
    for(int z=0;z<2;z++){
        U A=aa[z],B=bb[z],v=0;
        if(A&&B){
            for(int i=0;i<n;i++)v=max(v,A*usc(a[i].h,d)+B*usc(a[i].t,d));
            if((W)den0*weight*v*v<(W)19321*4*A*B*Q*Q*Q)return 6;
        }
    }
    Rat low={0,1},high={1,1};
    for(int k=0;k<base;k++){
        int bit=1<<k;
        U p=left[k],q=(1ULL<<cut[k])-p;
        Rat l={1,1},u={0,1},f={1,1},g={0,1};
        for(int i=0;i<n;i+=2*bit)for(int j=i;j<i+bit;j++){
            Pair x=a[j],y=a[j+bit];
            U dh=y.h-x.h,dt=x.t-y.t;
            add(&l,&u,dt,dh+dt);
            if(role[k]==1)add(&f,&g,dt,x.t+p*dt);
            if(role[k]==2)add(&f,&g,dh,y.h+(q-1)*dh);
        }
        if(lt(low,l))low=l;
        if(lt(u,high))high=u;
        if(lt(high,low))return 7;
        if(role[k]){
            if(lt(g,f))return 7;
            U m=role[k]==1?p:q-1;
            U w0=down((W)Q*m*f.p,f.q);
            U w1=min(Q,up((W)Q*(m+1)*g.p,g.q));
            update(&la,&lb,w0,w1,role[k]==2);
            if(la>lb)return 7;
        }
    }
    U lo_th=lf(low),up_th=uf(high);
    U a1=lo_th*hlo,a2=up_th*h;
    la=max(la,down(a1*Q,a1+(Q-lo_th)*t));
    lb=min(lb,up(a2*Q,a2+(Q-up_th)*tlo));
    if(la>lb)return 7;
    return 0;
}
static void visit(int d){
    if(nodes==limit)return;
    nodes++;
    if(d>depth)depth=d;
    Pair *a=grid[d];
    int k=0,stat=screen(a,d,&k);
    if(stat){leaves[stat]++;return;}
    if(d==cap){
        unresolved++;
        if(brief&&unresolved<=1){
            printf("OPEN");
            for(int i=0;i<dim;i++)printf(" %llu/%llu",left[i],1ULL<<cut[i]);
            printf("\n");
        }
        return;
    }
    U bit=1ULL<<k;
    cut[k]++;left[k]*=2;
    for(U side=0;side<=1;side++){
        for(U j=0;j<(U)n;j++){
            Pair x=a[j],y=a[(j&~bit)|side*bit];
            grid[d+1][j]=(Pair){x.h+y.h,x.t+y.t};
        }
        visit(d+1);
        left[k]++;
    }
    left[k]=(left[k]-2)/2;cut[k]--;
}

typedef unsigned int A;
static A HX[32][N] __attribute__((aligned(64)));
static A TX[32][N] __attribute__((aligned(64)));
typedef A Vec __attribute__((vector_size(64),may_alias));
static inline A maxlin(const A *restrict x,const A *restrict y,A a,A b,int size,int shift){
    if(shift){
        const Vec *xx=(const Vec*)x,*yy=(const Vec*)y;
        Vec v={0};
        for(int i=0;i<(size>>4);i++){
            Vec z=(xx[i]>>shift)*a+(yy[i]>>shift)*b;
            v=__builtin_elementwise_max(v,z);
        }
        return __builtin_reduce_max(v)+a+b;
    }
    const Vec *xx=(const Vec*)x,*yy=(const Vec*)y;
    Vec v={0};
    for(int i=0;i<(size>>4);i++){
        Vec z=xx[i]*a+yy[i]*b;
        v=__builtin_elementwise_max(v,z);
    }
    return __builtin_reduce_max(v);
}
static inline void halve(const A *restrict x,A *restrict y,int size,int k,int b){
    const Vec *xx=(const Vec*)x;Vec *yy=(Vec*)y;
    int nvec=size>>4;
    if(k>=4){
        int bit=1<<(k-4),off=b*bit;
        for(int i=0;i<nvec;i++)yy[i]=xx[i]+xx[(i&~bit)|off];
    }else{
        int m=1<<k;
        const Vec idx={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
        Vec j=(idx&~(A)m)+(A)(b*m);
        for(int i=0;i<nvec;i++){
            Vec r=xx[i];
            Vec rr=(Vec)__builtin_ia32_permvarsi512((__attribute__((vector_size(64))) int)r,
                (__attribute__((vector_size(64))) int)j);
            yy[i]=r+rr;
        }
    }
}

static int switch_at;
/* Safe upper bound on h*t via a grid of integer linear supports.
   This part runs before the full derivative checks. */
static inline A fraction(U t,U h,A M){
    if(!t||!h)return 0;
    U q=(t*M+(t+h)/2)/(t+h);
    return q<M?q:0;
}
static inline int test_line(A *x,A*y,A q,A M,A L){
    if(!q)return 0;
    int shift=(L>(1u<<19))?__builtin_ctz(L)-19:0;
    U v=(U)maxlin(x,y,q,M-q,n,shift)<<shift;
    return (W)den0*v*v<(W)19321*4*q*(M-q)*L*L;
}
static int quick(int d,int *which){
    A *x=HX[d],*y=TX[d];
    A L=1u<<d,M=4096;
    A h=x[n-1],t=y[0];
    if((W)den0*h*t<(W)19321*L*L)return 1;
    U tmin=0,hmin=0,tmax=L,hmax=L;
    U best=0;
    U la=0,lb=L;
    *which=0;
    for(int k=0;k<dim;k++){
        int bit=1<<k;
        U p=left[k],q=(1ULL<<cut[k])-p;
        U dh=h-x[n-1-bit],dt=t-y[bit];
        U sc=4*(dh+dt)+(L>>cut[k]);
        if(sc>best){best=sc;*which=k;}
        if(role[k]==1){
            U hi=t+p*dt,lo=y[n-1]+(p+1)*(y[n-1-bit]-y[n-1]);
            tmax=min(tmax,hi);tmin=max(tmin,lo);
            lb=min(lb,(p+1)<<(d-cut[k]));
        }
        if(role[k]==2){
            U hi=h+(q-1)*dh,lo=x[0]+q*(x[bit]-x[0]);
            hmax=min(hmax,hi);hmin=max(hmin,lo);
            la=max(la,p<<(d-cut[k]));
        }
    }
    if(la>lb||tmin>tmax||hmin>hmax)return 2;
    /* h=lambda*H_B(1), t=(1-lambda)*T_A(0) if both colours occur.
       With just one colour, the other column retains its full-box maximum. */
    if(tmin||tmax!=L){
        if((W)den0*h*tmax*(L-la)<(W)19321*L*L*L)return 5;
    }
    if(hmin||hmax!=L){
        if((W)den0*t*hmax*lb<(W)19321*L*L*L)return 5;
    }
    if((tmin||tmax!=L)&&(hmin||hmax!=L)){
        if((W)den0*hmax*tmax<(W)19321*4*L*L)return 5;
    }
    A s=fraction(t-y[n-1],h-x[0],M);
    if(test_line(x,y,s,M,L))return 6;
    if(d>=6){
        A r=fraction((U)t+y[n-1],(U)h+x[0],M);
        if(r!=s&&test_line(x,y,r,M,L))return 6;
    }
    return 0;
}
static void branch(int d){
    if(nodes==limit)return;
    if(d>=switch_at){
        for(int i=0;i<n;i++)grid[d][i]=(Pair){HX[d][i],TX[d][i]};
        visit(d);
        return;
    }
    nodes++;if(d>depth)depth=d;
    int k=0,stat=quick(d,&k);
    if(stat){leaves[stat]++;return;}
    cut[k]++;left[k]*=2;
    for(int b=0;b<2;b++){
        halve(HX[d],HX[d+1],n,k,b);
        halve(TX[d],TX[d+1],n,k,b);
        branch(d+1);
        left[k]++;
    }
    left[k]=(left[k]-2)/2;cut[k]--;
}

int main(int argc,char **argv){
    init();
    limit=(argc>1)?atoi(argv[1]):100000;
    cap=(argc>2)?atoi(argv[2]):45;
    brief=(argc>3)?atoi(argv[3]):0;
    switch_at=argc>4?atoi(argv[4]):24;
    if(!limit||cap<1||cap>MAXD||switch_at<0||switch_at>31||switch_at>cap)abort();
    int index,k0;char name[192],labels[14],txt[N+1];
    while(scanf("%d%191s%d%d%13s%4096s",&index,name,&k0,&dim,labels,txt)==6){
        if(k0<5||k0>9||!(k0&1))abort();
        den0=1000000ULL<<(k0-5);
        if(dim<5||dim>12||txt[1<<dim]||labels[dim])abort();
        base=dim;n=1<<dim;
        for(int i=0;i<dim;i++){
            if(labels[i]<'0'||labels[i]>'6')abort();
            role[i]=labels[i]-'0';
            if(role[i]>=3&&base==dim)base=i;
            if(role[i]<3&&base<dim)abort();
            left[i]=cut[i]=0;
        }
        for(int j=0;j<n;j++){
            if(txt[j]<'0'||txt[j]>'2')abort();
            HX[0][j]=txt[j]=='1';TX[0][j]=txt[j]=='2';
        }
        for(int i=1;i<=7;i++)leaves[i]=0;
        depth=0;nodes=unresolved=0;
        if(base==dim)branch(0);
        else{for(int j=0;j<n;j++)grid[0][j]=(Pair){HX[0][j],TX[0][j]}; visit(0);}
        U sum=0;for(int i=1;i<=7;i++)sum+=leaves[i];
        printf("%d %s %d %d %s %s %llu %d %llu",index,name,k0,dim,labels,(!unresolved&&nodes<limit&&2*sum==nodes+1)?"closed":"open",nodes,depth,unresolved);
        for(int i=1;i<=7;i++)printf(" %llu",leaves[i]);
        printf("\n");fflush((void*)0);
    }
    return 0;
}
