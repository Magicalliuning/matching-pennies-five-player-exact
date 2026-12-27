/* Integer vertex checks, lazy stationarity pass.
   All pruning is exact. Block storage uses 32 bits at shallow levels. */
typedef unsigned long long U;
typedef unsigned __int128 W;
typedef unsigned int A;
typedef unsigned char B;
extern int printf(const char *,...);
extern int scanf(const char *,...);
extern int fflush(void *);
extern int atoi(const char *);
extern void abort(void);
enum {MAXD=48, MAXN=10, MAXS=1<<MAXN};
typedef struct {U x,y;} Data;
typedef struct {U p,q;} Rat;
static int n,N,splitlim;
static U count,limit,why[16],fail,md;
static A cut[MAXN];
static Data wd[MAXD+1][MAXS];
static A HX[32][MAXS] __attribute__((aligned(64)));
static A TX[32][MAXS] __attribute__((aligned(64)));
static int lt(Rat a,Rat b){return (W)a.p*b.q<(W)b.p*a.q;}
static Rat minr(Rat a,Rat b){return lt(a,b)?a:b;}
static Rat maxr(Rat a,Rat b){return lt(a,b)?b:a;}
static int exact(Data *D,int dep,int *kbest){
    U L=1ULL<<dep;
    const U threshold=(139*L+999)/1000;
    if(D[N-1].x<threshold||D[0].y<threshold) return 5;
    const Rat null={0,1},one={1,1};
    Rat s=null,t=one;
    for(int m=0;m<N;m++){
        U h=D[m].x,u=D[m].y;
        if(h>=threshold&&u>=threshold){s=one;t=null;break;}
        if(h>=threshold && h>u){
           Rat r={139*L-1000*u,1000*(h-u)};
           t=minr(t,r);
        }
        if(u>=threshold && h<u){
           Rat r={1000*u-139*L,1000*(u-h)};
           s=maxr(s,r);
        }
    }
    if(lt(s,t))return 6;
    Rat al=null,be=one;
    U best=0;*kbest=0;
    for(int k=0;k<n;k++){
        int bit=1<<k;
        Rat a=one,b=null;U mx=0;
        for(int i=0;i<N;i+=(bit<<1))for(int j=i;j<i+bit;j++){
            U h=D[j+bit].x-D[j].x,u=D[j].y-D[j+bit].y;
            if(h+u){
                Rat r={u,u+h};
                a=minr(a,r);b=maxr(b,r);
                mx=h+u>mx?h+u:mx;
            }
        }
        al=maxr(al,a);be=minr(be,b);
        if(lt(be,al))return 7;
        if(mx>best){best=mx;*kbest=k;}
    }
    int may=0,mb=0;
    for(int i=0;i<N;i++){
       U h=D[i].x,u=D[i].y;
       Rat r=h>=u?be:al;
       if(((W)r.p*h+(W)(r.q-r.p)*u)*1000>=(W)139*L*r.q){
         may|=i;mb|=(N-1)^i;
       }
    }
    if(may!=N-1||mb!=N-1)return 8;
    return 0;
}
static void deep(int dep){
    if(count>=limit)return;
    count++; if(dep>(int)md)md=dep;
    Data *D=wd[dep];
    int k=-1,v=exact(D,dep,&k);
    if(v){why[v]++;return;}
    if(dep==MAXD){fail++;return;}
    int bit=1<<k;
    for(int b=0;b<2;b++){
        Data *R=wd[dep+1];
        for(int i=0;i<N;i++){
            Data a=D[i],y=D[(i&~bit)+b*bit];
            R[i]=(Data){a.x+y.x,a.y+y.y};
        }
        deep(dep+1);
    }
}
typedef A Vec __attribute__((vector_size(64),may_alias));
static inline A maxlin(const A *restrict x,const A *restrict y,A a,A b,int size){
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
static inline A lincost(const A *x,const A *y,int q,int i){
    return q*x[i]+(32-q)*y[i];
}
static int shallow(int dep, int *kbest){
    A *x=HX[dep], *y=TX[dep];
    A l=1u<<dep;
    A maxh=x[N-1],maxt=y[0];
    if((U)1000*maxh<(U)139*l||(U)1000*maxt<(U)139*l)return 1;
    A dx=maxh-x[0],dy=maxt-y[N-1];
    A q=dx+dy? (32*dy+(dx+dy)/2)/(dx+dy) : 16;
    U bar=((U)139*32*l+999)/1000;
    if(lincost(x,y,q,0)<bar&&lincost(x,y,q,N-1)<bar){
        if(maxlin(x,y,q,32-q,N)<bar)return 2;
        if(dep>=11){
           A h=0,t=0,big=0;
           for(int i=0;i<N;i++){A p=lincost(x,y,q,i);if(p>big){big=p;h=x[i];t=y[i];}}
           if(h>t&&h>x[0]){
              A a=maxt-t,b=h-x[0];
              A q1=(32*a+(a+b)/2)/(a+b);
              if(q1!=q&&maxlin(x,y,q1,32-q1,N)<bar)return 3;
           }
           if(t>h&&t>y[N-1]){
              A a=t-y[N-1],b=maxh-h;
              A q1=(32*a+(a+b)/2)/(a+b);
              if(q1!=q&&maxlin(x,y,q1,32-q1,N)<bar)return 3;
           }
        }
    }
    A best=0;*kbest=0;
    for(int k=0;k<n;k++){
        A a=maxh-x[N-1-(1<<k)],b=maxt-y[1<<k];
        A score=a+b+(l>>cut[k]);
        if(score>best){best=score;*kbest=k;}
    }
    return 0;
}
static void tree(int dep){
    if(count>=limit)return;
    if(dep>=splitlim){
       for(int i=0;i<N;i++)wd[dep][i]=(Data){HX[dep][i],TX[dep][i]};
       deep(dep);return;
    }
    count++;if(dep>(int)md)md=dep;
    int k=-1,v=shallow(dep,&k);
    if(v){why[v]++;return;}
    cut[k]++;
    for(int b=0;b<2;b++){
        halve(HX[dep],HX[dep+1],N,k,b);
        halve(TX[dep],TX[dep+1],N,k,b);
        tree(dep+1);
    }
    cut[k]--;
}
static int run(int id,const char*s){
    N=1<<n;
    for(int i=0;i<N;i++){HX[0][i]=s[i]=='1';TX[0][i]=s[i]=='2';}
    if(s[N]!=0)abort();
    count=0;md=0;fail=0;
    for(int i=0;i<16;i++)why[i]=0;
    tree(0);
    U l=fail;for(int i=1;i<16;i++)l+=why[i];
    int ok=count==2*l-1&&!fail;
    printf("%d %s %llu %llu %llu",id,ok?"closed":"open",count,md,fail);
    for(int i=1;i<=8;i++)printf(" %llu",why[i]);
    printf("\n");fflush((void*)0);
    return ok;
}
int main(int argc,char **argv){
    int id;char s[MAXS+1];
    limit=argc>1?(U)atoi(argv[1]):500000;
    splitlim=argc>2?atoi(argv[2]):25;
    if(splitlim>26||splitlim<1)abort();
    while(scanf("%d%d%1024s",&id,&n,s)==3){
        if(n<4||n>MAXN)abort();
        run(id,s);
    }
    return 0;
}
