/* Rational branch certificate for the partial-table boxes from farch / force.
 * Input alternates group descriptors (-1-indexed) and hole records.
 * Each endpoint has four bounds: lower and upper H, lower and upper T.
 * No floating point.  Products and comparisons use at most 128 bits.
 */
typedef unsigned long long U;
typedef unsigned __int128 W;
typedef unsigned A;
extern int printf(const char *,...);
extern int scanf(const char *,...);
extern int fflush(void *);
extern int atoi(const char *);
extern void abort(void);
enum {N=1024,DEPLIM=48,LEVEL=55};

static U left[10];
static int cut[10],pair[5][5],star[5][4],tie[30][4],idx[5][16];
static A must[2][N],unknown;
static U legal[5];
static int width[5],shift[5],match[30],ntypes;
static void init(void){
   int k=0;
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)pair[i][j]=pair[j][i]=k++;
   for(int i=0;i<5;i++){
       k=0;
       for(int j=0;j<5;j++)if(i!=j)star[i][k++]=pair[i][j];
   }
}
static void read_group(void){
   ntypes=0;
   for(int i=0;i<5;i++){
      if(scanf("%d%llu",width+i,legal+i)!=2)abort();
      if(width[i]<0||width[i]>6||!legal[i])abort();
      shift[i]=ntypes;ntypes+=width[i];
      int seen=0;
      for(int z=0;z<16;z++){
         int val;
         if(scanf("%d",&val)!=1||val<0||val>=ntypes+2)abort();
         idx[i][z]=val;
         if(val<2)continue;
         int j=val-2;if(j<shift[i])abort();
         for(int b=0;b<4;b++)tie[j][b]=star[i][b];
         match[j]=z;seen|=1<<(j-shift[i]);
      }
      if(seen!=(1<<width[i])-1)abort();
   }
   unknown=(1u<<ntypes)-1;
   for(int m=0;m<N;m++){
      A bit=0;int h=1,t=1;
      for(int i=0;i<5;i++){
         int z=0;for(int j=0;j<4;j++)z|=((m>>star[i][j])&1)<<j;
         int val=idx[i][z];
         if(!val)h=0;
         else if(val==1)t=0;
         else bit|=1u<<(val-2);
      }
      must[0][m]=h?bit:~0u;must[1][m]=t?bit:~0u;
   }
}
static int impossible(A hn,A tn){
    for(int i=0;i<5;i++){
       A sz=(1u<<width[i])-1;
       if((((hn|tn)>>shift[i])&sz)!=sz)continue;
       A val=(tn>>shift[i])&sz;
       if(!(legal[i]>>val&1))return 1;
    }
    return 0;
}

typedef struct {U h,t,x,y;} Box; /* h,t are upper; x,y are lower */
static Box table[LEVEL][N];
typedef struct {U p,q;} Rat;
static int lt(Rat a,Rat b){return (W)a.p*b.q<(W)b.p*a.q;}
static Rat minr(Rat a,Rat b){return lt(a,b)?a:b;}
static Rat maxr(Rat a,Rat b){return lt(a,b)?b:a;}

/* The lower and upper polynomials remain valid on the entire unit
   interval on each axis, not just the archived subinterval. */
static int impossible_cell(Box *D,int dep,int *kbest,U *maxdelta,U *maxgap){
    U L=1ULL<<dep;
    const U bar=(139*L+999)/1000;
    if(D[N-1].h<bar||D[0].t<bar)return 1;
    const Rat zero={0,1},one={1,1};
    Rat s=zero,t=one;
    U gap=0;
    int test=1;
    for(int m=0;m<N;m++){
        U h=D[m].h,u=D[m].t;
        U diff=h-D[m].x+u-D[m].y;
        if(diff>gap)gap=diff;
        if(test){
            if(h>=bar&&u>=bar){test=0;continue;}
            if(h>=bar&&h>u){
                Rat r={139*L-1000*u,1000*(h-u)};
                t=minr(t,r);
            }else if(u>=bar&&h<u){
                Rat r={1000*u-139*L,1000*(u-h)};
                s=maxr(s,r);
            }
            if(!lt(s,t))test=0;
        }
    }
    if(test)return 2;
    Rat al=zero,be=one;
    U best=0;*kbest=0;
    for(int k=0;k<10;k++){
        int bit=1<<k;
        U p=left[k],q=(1ULL<<cut[k])-p;
        U h=D[N-1].h,t=D[0].t;
        U dh=h-D[N-1-bit].h,dt=t-D[bit].t;
        U H0=h-(p+1)*dh,H1=h+(q-1)*dh;
        U T0=t+p*dt,T1=t-q*dt;
        if(!H0)be=minr(be,(Rat){p+1,p+q});
        if(!T1)al=maxr(al,(Rat){p,p+q});
        if(H0<bar)be=minr(be,(Rat){1000*T0-139*L,1000*(T0-H0)});
        if(T1<bar)al=maxr(al,(Rat){139*L-1000*T1,1000*(H1-T1)});
        if(lt(be,al))return 3;
    }
    for(int k=0;k<10;k++){
        int bit=1<<k;
        U p=left[k],q=(1ULL<<cut[k])-p;
        Rat a=one,b=zero;U mx=0;
        for(int i=0;i<N;i+=2*bit)for(int j=i;j<i+bit;j++){
            Box r=D[j],w=D[j+bit];
            U dh=w.h-r.h,dt=r.t-w.t,dx=w.x-r.x,dy=r.y-w.y;
            U diff=dh+dt+dx+dy;
            if(diff>mx)mx=diff;
            if(!a.p&&b.p==b.q)continue;
            U H0=r.h-p*dh,H1=w.h+(q-1)*dh,X0=r.x-p*dx,X1=w.x+(q-1)*dx;
            U T0=r.t+p*dt,T1=w.t-(q-1)*dt,Y0=r.y+p*dy,Y1=w.y-(q-1)*dy;
            U h0=X1>H0?X1-H0:0,h1=H1-X0;
            U t0=Y0>T1?Y0-T1:0,t1=T0-Y1;
            if(h1+t0)a=minr(a,(Rat){t0,t0+h1});
            if(h0+t1)b=maxr(b,(Rat){t1,t1+h0});
        }
        al=maxr(al,a);be=minr(be,b);
        if(lt(be,al))return 3;
        if(mx>best){best=mx;*kbest=k;}
    }
    int may=0,mb=0;
    for(int i=0;i<N;i++){
        U h=D[i].h,u=D[i].t;
        Rat r=h>=u?be:al;
        if(((W)r.p*h+(W)(r.q-r.p)*u)*1000>=(W)139*L*r.q){
            may|=i;mb|=(N-1)^i;
            if(may==N-1&&mb==N-1)break;
        }
    }
    if(may!=N-1||mb!=N-1)return 4;
    *maxdelta=best;*maxgap=gap;
    return 0;
}
static int possible(A z,A forbid){return z!=~0u&&!(z&forbid);}
static void rebuild(Box *d,A hn,A tn){
    for(int i=0;i<N;i++){
        A a=must[0][i],b=must[1][i];
        d[i]=(Box){possible(a,hn),possible(b,tn),possible(a,unknown&~tn),possible(b,unknown&~hn)};
    }
    for(int k=0;k<10;k++){
        int bit=1<<k;
        U p=left[k],q=(1ULL<<cut[k])-p-1;
        for(int z=0;z<N;z+=2*bit)for(int i=z;i<z+bit;i++){
            Box a=d[i],b=d[i+bit];
            #define STEP(F) do{U u=q*a.F+p*b.F;d[i].F=u+a.F;d[i+bit].F=u+b.F;}while(0)
            STEP(h);STEP(t);STEP(x);STEP(y);
            #undef STEP
        }
    }
}
static int choose_bit(int d,A options){
   int best=-1;U top=0;
   for(int i=0;i<5;i++)for(int z=0;z<16;z++){
       int j=idx[i][z]-2;
       if(j<0||!(options>>j&1))continue;
       U p=1ULL<<d;
       for(int b=0;b<4;b++){
           int k=star[i][b];
           U den=1ULL<<cut[k],a=(z>>b&1)?(U)(left[k]+1):den-left[k];
           p=(p>>cut[k])*a;
       }
       if(p>top){best=j;top=p;}
   }
   if(best<0)abort();
   return best;
}
static U nodes,hits[6],fail,ties,ps,limit;
static int md,ml,tune;
static void recurse(int lev,int dep,A hn,A tn){
    if(nodes>=limit)return;
    nodes++;
    if(lev>=LEVEL||dep>DEPLIM)abort();
    if(lev>ml)ml=lev;
    if(dep>md)md=dep;
    if(impossible(hn,tn)){hits[5]++;return;}
    int k=-1;U delta=0,gap=0;
    Box *d=table[lev];
    int outcome=impossible_cell(d,dep,&k,&delta,&gap);
    if(outcome){hits[outcome]++;return;}
    A remain=unknown&~(hn|tn);
    if(remain&&(dep>=DEPLIM||gap*tune>=delta)){
       ties++;
       A bit=1u<<choose_bit(dep,remain);
       rebuild(table[lev+1],hn|bit,tn);
       recurse(lev+1,dep,hn|bit,tn);
       if(nodes>=limit)return;
       rebuild(table[lev+1],hn,tn|bit);
       recurse(lev+1,dep,hn,tn|bit);
    }else if(dep<DEPLIM){
       ps++;
       int bit=1<<k;cut[k]++;left[k]*=2;
       for(int b=0;b<2;b++){
          for(int i=0;i<N;i++){
              Box f=d[i],g=d[(i&~bit)|b*bit];
              table[lev+1][i]=(Box){f.h+g.h,f.t+g.t,f.x+g.x,f.y+g.y};
          }
          recurse(lev+1,dep+1,hn,tn);
          left[k]++;
       }
       left[k]=(left[k]-2)/2;cut[k]--;
    }else fail++;
}
int main(int argc,char **argv){
   init();
   limit=argc>1?(U)atoi(argv[1]):2000000;
   tune=argc>2?atoi(argv[2]):4;
   if(tune<1||tune>128)abort();
   int key=-1,g=-1,j=0;
   while(scanf("%d",&key)==1){
      if(key<0){g=-key-1;read_group();continue;}
      if(key/1024!=g)abort();
      A hn,tn;
      if(scanf("%u%u",&hn,&tn)!=2||(hn&tn)||((hn|tn)&~unknown))abort();
      int dep=0;
      for(int i=0;i<10;i++){
         if(scanf("%llu%d",left+i,cut+i)!=2||cut[i]<1||cut[i]>21||left[i]>=(1ULL<<cut[i]))abort();
         if((left[i]>>(cut[i]-1))!=(U)((key>>i)&1))abort();
         dep+=cut[i];
      }
      if(dep!=26&&dep!=30)abort();
      nodes=ties=ps=fail=0;md=ml=0;
      for(int i=1;i<=5;i++)hits[i]=0;
      rebuild(table[0],hn,tn);
      recurse(0,dep,hn,tn);
      U leaf=fail;for(int i=1;i<=5;i++)leaf+=hits[i];
      printf("%d %d %s %llu %llu %llu %llu %d %d",j++,key,
        !fail&&leaf*2==nodes+1?"closed":"open",nodes,ps,ties,fail,md,ml);
      for(int i=1;i<=5;i++)printf(" %llu",hits[i]);
      printf("\n");
      fflush((void*)0);
   }
   return 0;
}
