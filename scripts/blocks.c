/* Exact integer two-player block optimization for n=5.
   With third-party rules fixed, every deterministic monotone policy of
   the block gives a point (H,T). The shared die can coordinate any two
   policies. Optimize product or minimum on the upper hull using all 65
   grid weights. This is a search, not an outer bound on all profiles. */
typedef unsigned long long U;
typedef unsigned __int128 Big;
extern int printf(const char *,...);
extern int fflush(void *);
extern void abort(void);
extern int atoi(const char *);
static U seed=1;
static unsigned rnd(void){
  seed ^= seed<<13; seed ^= seed>>7; seed ^= seed<<17; return (unsigned)(seed>>5);
}
enum {N=5, E=10, M=64};
static int v[E],w[E],pos[E][N],which[N][N],pat[1024][N],mask3[20],mask4[168],drop[4][16];
static int dense[E][512],xhat[E][512],yhat[E][512];
typedef struct{int p[E],f[N];} State;
typedef struct{ U h,t; int a,b; } Point;
static void init(void){
 int cnt=0;
 for(int i=0;i<5;i++){int b=0;for(int j=0;j<5;j++)if(i!=j){
   if(i<j){v[cnt]=i;w[cnt]=j;which[i][j]=which[j][i]=cnt++;}
   pos[which[i][j]][i]=b++;
 }}
 for(int j=0;j<4;j++)for(int r=0;r<16;r++)
   drop[j][r]=(r&((1<<j)-1))|((r>>(j+1))<<j);
 for(int r=0;r<1024;r++)for(int j=0;j<10;j++)if(r>>j&1){
   pat[r][v[j]]|=1<<pos[j][v[j]];pat[r][w[j]]|=1<<pos[j][w[j]];}
 for(int e=0;e<10;e++)for(int s=0;s<512;s++){
   int r=(s&((1<<e)-1)) + ((s>>e)<<(e+1));dense[e][s]=r;
   xhat[e][s]=drop[pos[e][v[e]]][pat[r][v[e]]];
   yhat[e][s]=drop[pos[e][w[e]]][pat[r][w[e]]];
 }
 for(int d=3;d<=4;d++) {
   int c=0;
   for(int f=0;f<(1<<(1<<d));f++){
     int good=1;
     for(int r=0;r<(1<<d)&&good;r++)if(f>>r&1)
       for(int j=0;j<d;j++)if(!(f>>(r|1<<j)&1)){good=0;break;}
     if(good) (d==3?mask3:mask4)[c++]=f;
   }
   if(c!=(d==3?20:168))abort();
 }
}
static Point eval(const State *s){
  U a=0,b=0;
  for(int r=0;r<1024;r++){
    int sum=0;
    for(int i=0;i<5;i++)sum+=s->f[i]>>pat[r][i]&1;
    if(sum&&sum!=5)continue;
    U z=1;
    for(int i=0;i<10;i++)z*=r>>i&1?s->p[i]:M-s->p[i];
    if(sum==5)a+=z;else b+=z;
  }
  return (Point){a,b,0,0};
}
static int better(Point p,Point q,int mode){
  U v1=p.h<p.t?p.h:p.t, v2=q.h<q.t?q.h:q.t;
  Big a=(Big)p.h*p.t,b=(Big)q.h*q.t;
  if(mode&&v1!=v2)return v1>v2;
  if(a!=b)return a>b;
  return v1>v2;
}
static int merge(int pos1,int f1,int f2){
  int f=0;
  for(int r=0;r<16;r++)f|=(((r>>pos1&1?f2:f1)>>drop[pos1][r])&1)<<r;
  return f;
}
static Point step(State *s,int e,Point old,int mode,int *progress){
  U h[8][8]={{0}},t[8][8]={{0}};
  int a=v[e],b=w[e];
  U mass[512];
  mass[0]=1;
  int k=1;
  for(int j=0;j<10;j++)if(j!=e){
    for(int r=0;r<k;r++){mass[r+k]=mass[r]*s->p[j];mass[r]*=(M-s->p[j]);}
    k*=2;
  }
  for(int u=0;u<512;u++)if(mass[u]){
    int r=dense[e][u],n=0;
    for(int j=0;j<5;j++)if(j!=a&&j!=b)n+=s->f[j]>>pat[r][j]&1;
    if(n==3)h[xhat[e][u]][yhat[e][u]]+=mass[u];
    if(n==0)t[xhat[e][u]][yhat[e][u]]+=mass[u];
  }
  Point hull[401];int count=0;
  for(int i=0;i<20;i++){
    int f=mask3[i];
    U q[8]={0},l[8]={0};
    for(int x=0;x<8;x++)for(int y=0;y<8;y++){
      if(f>>x&1)q[y]+=h[x][y];else l[y]+=t[x][y];
    }
    for(int j=0;j<20;j++){
      int g=mask3[j];U H=0,T=0;
      for(int y=0;y<8;y++){
        if(g>>y&1) H+=q[y];else T+=l[y];
      }
      int r=0;
      while(r<count&&hull[r].h<H)r++;
      if(r<count&&hull[r].t>=T)continue;
      int z=r;
      if(z<count&&hull[z].h==H)z++;
      while(r>0&&hull[r-1].t<=T)r--;
      if(z==r){for(int j0=count;j0>r;j0--)hull[j0]=hull[j0-1];count++;}
      else {for(int j0=z;j0<count;j0++)hull[r+1+j0-z]=hull[j0];count-=z-r-1;}
      hull[r]=(Point){H,T,f,g};
    }
  }
  int m=0;
  for(int j=0;j<count;j++){
    Point d=hull[j];
    while(m>=2){
      Point x=hull[m-2],y=hull[m-1];

      if((Big)(x.t-y.t)*(d.h-y.h)<(Big)(y.t-d.t)*(y.h-x.h))break;
      m--;
    }
    hull[m++]=d;
  }
  Point best=old;
  int win=-1,pbest=0;
  if(m==1)hull[m++]=hull[0];
  for(int j=1;j<m;j++)for(int p=0;p<=M;p++){
    Point x=hull[j-1],y=hull[j],u={(M-p)*x.h+p*y.h,(M-p)*x.t+p*y.t,0,0};
    if(better(u,best,mode)){best=u;win=j;pbest=p;}
  }
  if(win>0){
    Point x=hull[win-1],y=hull[win];s->p[e]=pbest;
    s->f[a]=merge(pos[e][a],x.a,y.a);
    s->f[b]=merge(pos[e][b],x.b,y.b);
    *progress=1;
    Point got=eval(s);
    if(got.h!=best.h||got.t!=best.t)abort();
  }
  return best;
}
static void dump(int k,const State *s,Point v1,int mode){
  printf("step %d mode %d H %llu T %llu p",k,mode,v1.h,v1.t);
  for(int t=0;t<10;t++)printf(" %d",s->p[t]);
  printf(" masks");for(int i=0;i<5;i++)printf(" %d",s->f[i]);printf("\n");fflush((void*)0);
}
static int active(const State *s,int i,int e){
  int z=1<<pos[e][i];
  int one=0,zero=0;
  for(int j=0;j<5;j++)if(j!=i){
    int link=which[i][j],bit=1<<pos[link][i];
    if(s->p[link]==0)zero|=bit;
    if(s->p[link]==M)one|=bit;
  }
  for(int r=0;r<16;r++)if((r&one)==one&&!(r&zero)&&
    (s->f[i]>>r&1)!=(s->f[i]>>(r|z)&1))return 1;
  return 0;
}
static int isconnected(const State *s){
  int xs=1;
  for(int it=0;it<5;it++)for(int e=0;e<10;e++)if(s->p[e]&&s->p[e]<M&&
    active(s,v[e],e)&&active(s,w[e],e)&&((xs>>v[e]&1)||(xs>>w[e]&1)))xs|=1<<v[e]|1<<w[e];
  return xs==31;
}
int main(int argc,char **argv){
  int runs=argc>1?atoi(argv[1]):20;
  init();Point best[2]={{0}},connected[2]={{0}};int stats[2]={0};
  for(int r=0;r<runs;r++){
    State s;int order[10];
    for(int j=0;j<10;j++){order[j]=j;s.p[j]=16+(rnd()%33);}
    for(int i=0;i<5;i++)s.f[i]=mask4[1+rnd()%166];
    Point cur=eval(&s);
    for(int mode=0;mode<2;mode++){
      int count;
      for(count=0;count<80;count++){
        int progress=0;
        for(int i=9;i>0;i--){int y=rnd()%(i+1),j=order[i];order[i]=order[y];order[y]=j;}
        for(int j=0;j<10;j++)cur=step(&s,order[j],cur,mode,&progress);
        if(!progress)break;
      }
      if(better(cur,best[mode],mode)){dump(r,&s,cur,mode);best[mode]=cur;}
      if(isconnected(&s)){
        stats[mode]++;
        if(better(cur,connected[mode],mode)){dump(r,&s,cur,mode+2);connected[mode]=cur;}
      }
    }
  }
  printf("runs %d connected %d %d\n",runs,stats[0],stats[1]);return 0;
}
