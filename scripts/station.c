/* Exact bisection of the multiaffine game, using projected stationarity. */
typedef unsigned long long U;
typedef unsigned __int128 W;
typedef __int128 I;
extern int printf(const char *,...);
extern int scanf(const char *,...);
extern int fflush(void *);
extern int atoi(const char *);
extern void abort(void);
enum { MAXD=53, MAXN=10, MAXS=1<<MAXN };
typedef struct {U x,y;} Data;
typedef struct {U p,q;} Rat;
typedef struct { Rat a,b; } Range;
static Data work[MAXD+1][MAXS];
static int n,N;
static U cnt,limit,counts[10],cuts[MAXN],pos[MAXN],leaves,fail;
static int md, maxd,details;
static int lt(Rat a,Rat b){return (W)a.p*b.q<(W)b.p*a.q;}
static Rat minr(Rat a,Rat b){return lt(a,b)?a:b;}
static Rat maxr(Rat a,Rat b){return lt(a,b)?b:a;}
static int lower(Rat t,Rat lo,Rat hi){return lt(t,lo)||lt(hi,t);}
static int verify(Data *D,int dep,int *kbest){
    const U L=1ULL<<dep;
    const Rat null={0,1},one={1,1};
    /* coarse target 139/1000 */
    const U threshold=(139*L+999)/1000;
    if(D[N-1].x<threshold||D[0].y<threshold) return 1;
    /* Can any mixture of the box corners reach both targets? */
    Rat s=null,t=one;
    U floor=0;
    for(int m=0;m<N;m++){
        U h=D[m].x,u=D[m].y;
        if(h>=threshold&&u>=threshold){s=one;t=null;break;}
        if(h>=threshold && h>u){
           Rat r={ (U)((W)139*L-(W)1000*u),1000*(h-u) };
           t=minr(t,r);
        }
        if(u>=threshold && h<u){
           Rat r={ (U)((W)1000*u-(W)139*L),1000*(u-h) };
           s=maxr(s,r);
        }
    }
    if(lt(s,t))return 2;
    Rat lo=null,hi=one;
    U best=0;*kbest=0;
    for(int k=0;k<n;k++){
        int bit=1<<k;
        Rat a=one,b=null;U mx=0;
        for(int i=0;i<N;i+=(bit<<1)){
            for(int j=i;j<i+bit;j++){
                U h=D[j+bit].x-D[j].x,u=D[j].y-D[j+bit].y;
                if(h+u){
                    Rat r={u,u+h};
                    a=minr(a,r);b=maxr(b,r);
                    mx=h+u>mx?h+u:mx;
                }
            }
        }
        lo=maxr(lo,a);hi=minr(hi,b);
        if(lt(hi,lo))return 3;
        if(mx>best){best=mx;*kbest=k;}
    }
    /* Multiaffine upper for all stationarity faces.
       On a box, if H=T=v and d_e(alpha H + (1-alpha) T)=0,
       the weighted objective equals v on both faces obtained by moving e.
       Each of the 2*n faces must have a corner permitting >=target. */
    U may=0, mb=0;
    for(int i=0;i<N;i++){
       U h=D[i].x,u=D[i].y;
       Rat r=h>=u?hi:lo;
       if(((W)r.p*h+(W)(r.q-r.p)*u)*1000>=(W)139*L*r.q){
         may|=i;mb|=(N-1)^i;
       }
    }
    if(may!=(U)N-1||mb!=(U)N-1)return 4;
    (void)floor;(void)lower;
    return 0;
}
static void solve(int dep){
    if(cnt>=limit)return;
    cnt++; if(dep>md)md=dep;
    Data *d=work[dep];int k=-1;
    int v=verify(d,dep,&k);
    if(v){counts[v]++;return;}
    if(dep==maxd){
        if(fail<3&&details){
            printf(" unresolved %d",dep);
            for(int j=0;j<n;j++)printf(" %llu/%llu",pos[j],1ULL<<cuts[j]);
            printf("\n");
        }
        fail++;return;
    }
    int bit=1<<k;cuts[k]++;pos[k]*=2;
    for(int b=0;b<2;b++){
        Data *r=work[dep+1];
        for(int i=0;i<N;i++){
            Data x=d[i],y=d[(i&~bit)+b*bit];
            r[i]=(Data){x.x+y.x,x.y+y.y};
        }
        solve(dep+1);pos[k]++;
    }
    cuts[k]--;pos[k]=(pos[k]-2)/2;
}
int main(int argc,char **argv){
    int id;char s[MAXS+1];
    limit=argc>1?(U)atoi(argv[1]):100000;
    maxd=argc>2?atoi(argv[2]):MAXD;
    details=argc>3?atoi(argv[3]):0;
    if(maxd>MAXD||maxd<1)abort();
    while(scanf("%d%d%1024s",&id,&n,s)==3){
        if(n<1||n>MAXN)abort();
        N=1<<n;
        for(int i=0;i<N;i++)work[0][i]=(Data){s[i]=='1',s[i]=='2'};
        if(s[N]!=0)abort();
        cnt=0;md=0;fail=0;leaves=0;
        for(int i=0;i<10;i++)counts[i]=0;
        solve(0);
        U l=fail;
        for(int i=1;i<10;i++)l+=counts[i];
        printf("%d %s nodes %llu depth %d fail %llu hit",id,cnt==2*l-1&&!fail?"closed":"open",cnt,md,fail);
        for(int i=1;i<=4;i++)printf(" %llu",counts[i]);
        printf("\n");fflush((void*)0);
    }
    return 0;
}
