/* Simultaneous monotone table-family screen on a five-player, K5 with specified forced edges.
   Each undetermined local tie is provisionally allowed in both colours.
   Certified exclusions: empty local menus, a common linear upper bound,
   or incompatible stationarity requirements on the shared multiplier. */
typedef unsigned long long U;
typedef unsigned int A;
typedef unsigned char B;
typedef unsigned __int128 W;
extern int printf(const char *,...);
extern int scanf(const char *,...);
extern int fflush(void *);
extern int atoi(const char *);
extern void abort(void);
extern void *open_archive(const char*,const char*) __asm__("fopen");
extern int put_archive(void*,const char*,...) __asm__("fprintf");
extern int fclose(void*);
static void *archive;
static int key;
extern void *memcpy(void*,const void*,__SIZE_TYPE__);
enum {D=31,N=1024,MAXT=60};
static A H[MAXT][N] __attribute__((aligned(64)));
static A T[MAXT][N] __attribute__((aligned(64)));

static int cut[10],left[10],pair[5][5],star[5][4],tie[30][4],idx[5][16];
static A must[2][N],unknown;
static U legal[5];
static int width[5],shift[5],match[30],ntypes;
static U nodes,pruned,partial,budget,pcut,tcut,empty,stuck,maxdepth;
static int ratio,flag,details,s2;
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

/* For a stationary candidate, lambda H+(1-lambda)T must still attain
   the target with each single bias forced to 0 and to 1.  Upper-bound
   each term by monotonicity at the high (H) and low (T) corner of
   all other coordinates.  Extrapolation is applied to fixed upper
   polynomials, hence valid even outside the current cell. */
static inline int lambda_axes(const A *x,const A *y,int d){
    U L=1ULL<<d,raw=139*L, h=x[N-1],t=y[0];
    U a=0,b=1,c=1000,e=1;
    for(int k=0;k<10;k++){
        int bit=1<<k;
        U p=left[k],q=(1u<<cut[k])-p,dh=h-x[N-1-bit],dt=t-y[bit];
        U lo=h-(p+1)*dh,hi=t-q*dt;
        if(!lo&&(W)1000*(p+1)*e<(W)c*(p+q)){c=1000*(p+1);e=p+q;}
        if(!hi&&(W)1000*p*b>(W)a*(p+q)){a=1000*p;b=p+q;}
        if((W)a*e>(W)c*b)return 1;
        if(1000*lo<raw){
            U u=t+p*dt;
            U r=1000*u-raw,den=u-lo;
            if((W)r*e<(W)c*den){c=r;e=den;if((W)a*e>(W)c*b)return 1;}
        }
        if(1000*hi<raw){
            U u=h+(q-1)*dh;
            U r=raw-1000*hi,den=u-hi;
            if((W)r*b>(W)a*den){a=r;b=den;if((W)a*e>(W)c*b)return 1;}
        }
    }
    return 0;
}
static int npair,pa[25],pb[25],face[25][N/4];
static void forced_masks(void){
    A all=1023,none=1023;
    for(int m=0;m<N;m++){
        if(must[0][m]!=~0u)all&=(A)m;
        if(must[1][m]!=~0u)none&=~(A)m;
    }
    if(all&none)abort();
    npair=0;
    for(int e=0;e<10;e++)if(all>>e&1){
        for(int f=0;f<10;f++)if(none>>f&1){
            if(npair>=25)abort();
            pa[npair]=e;pb[npair]=f;
            int j=0;
            for(int i=0;i<N;i++)if((i&(1<<e))&&!(i&(1<<f)))face[npair][j++]=i;
            if(j!=N/4)abort();
            npair++;
        }
    }
}
/* For A=e and B=f, at the desired biases,
   H(f=1)+T(e=0)=w/lambda+w/(1-lambda)>=4w.
   Take the highest e and lowest f, then try every remaining corner. */
static inline int forced_pair(const A *x,const A *y,int dep){
    U bar=(556*(1ULL<<dep)+999)/1000;
    for(int k=0;k<npair;k++){
        int e=pa[k],f=pb[k],a=1<<e,b=1<<f;
        A p=left[e],q=(1u<<cut[f])-1-left[f];
        int ok=0;
        for(int j=0;j<N/4;j++){
            int i=face[k][j];
            A u=x[i+b]+q*(x[i+b]-x[i]);
            A v=y[i-a]+p*(y[i-a]-y[i]);
            if(u+v>=bar){ok=1;break;}
        }
        if(!ok)return 1;
    }
    return 0;
}
static inline int detect(A *x,A *y,int dep){
   A h=x[N-1],t=y[0],s=1u<<dep;
   U raw=(U)139*s;
   if((U)1000*h<raw||(U)1000*t<raw)return 1;
   A dx=h-x[0],dy=t-y[N-1];
   if((U)1000*x[0]>=raw||(U)1000*y[N-1]>=raw)return 0;
   if((W)1000*((U)dy*x[0]+(U)dx*t)>=(W)raw*(dx+dy))return 0;
   A scale=dep<=26?32u:1u<<(31-dep);
   A q=((U)scale*dy+(dx+dy)/2)/(dx+dy);
   U bar=(raw*scale+999)/1000;
   if(x[0]*q+t*(scale-q)<bar&&h*q+y[N-1]*(scale-q)<bar&&maxlin(x,y,q,scale-q,N)<bar)return 2;
   /* Exact intersection of admissible support slopes, scaled by 1000.
      Denominators <=2^30. All cross-products use unsigned 128 bits. */
   U a=(U)1000*t-raw,b=t-x[0],c=raw-(U)1000*y[N-1],d=h-y[N-1];
   for(int m=1;m<N-1;m++){
       A u=x[m],v=y[m];
       if(1000ull*u>=raw){
           if(1000ull*v>=raw)return 0;
           U r=raw-1000ull*v,w=u-v;
           if((W)r*d<(W)c*w){c=r;d=w;if((W)a*d>=(W)b*c)return 0;}
       }else if(1000ull*v>=raw){
           U r=1000ull*v-raw,w=v-u;
           if((W)r*b>(W)a*w){a=r;b=w;if((W)a*d>=(W)b*c)return 0;}
       }
   }
   return (W)a*d<(W)b*c;
}
/* Rebuild the upper controls from the two masks and the dyadic cell. */
static inline void rebuild(A *a,A forbid,int col){
    for(int i=0;i<N;i++){
       A m=must[col][i];
       a[i]=(m!=~0u&&!(m&forbid));
    }
    typedef A V __attribute__((vector_size(64),may_alias));
    for(int k=0;k<10;k++)if(cut[k]){
        A p=left[k],q=(1<<cut[k])-p;
        if(k<4){
           V *xx=(V*)a;
           int bit=1<<k;
           const V seq={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
           V sw=seq^(A)bit;
           V mask=(seq&(A)bit)!=0;
           for(int j=0;j<64;j++){
              V aa=xx[j];
              V bb=(V)__builtin_ia32_permvarsi512((__attribute__((vector_size(64))) int)aa,
                  (__attribute__((vector_size(64))) int)sw);
              V lower=(aa&~mask)|(bb&mask);
              V upper=(aa&mask)|(bb&~mask);
              V common=lower*(q-1)+upper*p;
              xx[j]=common+aa;
           }
        }else{
           int bit=1<<(k-4);
           V *xx=(V*)a;
           for(int i=0;i<64;i+=2*bit)for(int j=i;j<i+bit;j++){
               V u=xx[j],v=xx[j+bit],z=u*(q-1)+v*p;
               xx[j]=z+u;xx[j+bit]=z+v;
           }
        }
    }
}

/* Precompute forced consequences of any local partial truth table. */
static A forceH[5][64][64],forceT[5][64][64];
static void preprocess(void){
    for(int i=0;i<5;i++){
        int num=1<<width[i];
        for(int x=0;x<num;x++)for(int y=0;y<num;y++)if(!(x&y)){
            A common0=num-1,common1=num-1;int count=0;
            for(int z=0;z<num;z++)if((legal[i]>>z&1)&&!(z&x)&&(z&y)==y){
                common0&=~(A)z;
                common1&=(A)z;
                count++;
            }
            if(!count){common0=(A)x;common1=(A)y;}
            forceH[i][x][y]=common0<<shift[i];
            forceT[i][x][y]=common1<<shift[i];
        }
    }
}
static void imply(A *hn,A *tn){
    for(int i=0;i<5;i++){
        A mask=(1u<<width[i])-1;
        A x=(*hn>>shift[i])&mask, y=(*tn>>shift[i])&mask;
        *hn|=forceH[i][x][y];*tn|=forceT[i][x][y];
    }
}
/* A decision's importance is the sum over all its local occurrences.
   For a fixed pattern, the maximum probability is taken on that star's
   favourable corner.  Optionally blend the two monotone end corners. */
static inline int choose(A *x,A *y,int dep,A hn,A tn,int *is_tie){
    U l=1ULL<<dep;
    U best=0;int kbest=0;
    A h=x[N-1],t=y[0];
    for(int i=0;i<10;i++){
        U d=(U)(h-x[N-1-(1<<i)])+(t-y[1<<i]);
        U score=4*d+(l>>cut[i]);
        if(score>best){best=score;kbest=i;}
    }
    U tmax=0;int ti=-1;
    if(dep>=s2){
       U wt[30]={0};
       A bits=unknown&~(hn|tn);
       for(int i=0;i<5;i++)if(bits&(((1u<<width[i])-1)<<shift[i])){
          for(int m=0;m<16;m++){
              int j=idx[i][m]-2;
              if(j<0||!(bits>>j&1))continue;
              U a=l,b=l,c=l;
              for(int z=0;z<4;z++){
                 int e=star[i][z];U p=left[e],q=(1u<<cut[e])-p;
                 if(m>>z&1){a=(a>>cut[e])*(p+1);b=(b>>cut[e])*p;c=(c>>cut[e])*(p+1);}
                 else{a=(a>>cut[e])*(q-1);b=(b>>cut[e])*q;c=(c>>cut[e])*q;}
              }
              U val=flag==0?a+b:flag==1?c:flag==2?(a+b+c)/2:(a+b+c+c)/3;
              wt[j]+=val;
              if(wt[j]>tmax){tmax=wt[j];ti=j;}
          }
       }
    }
    if(ti>=0&&ratio*tmax>=best){
       *is_tie=1;return ti;
    }
    *is_tie=0;return kbest;
}
static void tree(int lev,int dep,A hn,A tn){
   if(nodes>=budget)return;
   nodes++;
   if((U)lev>maxdepth)maxdepth=lev;
   if(impossible(hn,tn)){empty++;return;}
   A *x=H[lev],*y=T[lev];
   if(detect(x,y,dep)||lambda_axes(x,y,dep)||forced_pair(x,y,dep)){
        pruned++;
        if((hn|tn)!=unknown)partial++;
        return;
   }
   int st;
   int k=choose(x,y,dep,hn,tn,&st);
   if(st&&dep<D-1){
       tcut++;
       for(int choice=0;choice<2;choice++){
          if(nodes>=budget)return;
          A ph=hn,pt=tn;
          if(!choice)ph|=1u<<k;else pt|=1u<<k;
          imply(&ph,&pt);
          if(ph!=hn)rebuild(H[lev+1],ph,0);
          else memcpy(H[lev+1],H[lev],sizeof(H[lev]));
          if(pt!=tn)rebuild(T[lev+1],pt,1);
          else memcpy(T[lev+1],T[lev],sizeof(T[lev]));
          tree(lev+1,dep,ph,pt);
       }
   }else if(dep<D-1){
       pcut++;
       cut[k]++;left[k]*=2;
       for(int b=0;b<2;b++){
           halve(H[lev],H[lev+1],N,k,b);
           halve(T[lev],T[lev+1],N,k,b);
           tree(lev+1,dep+1,hn,tn);
           left[k]++;
       }
       cut[k]--;left[k]=(left[k]-2)/2;
   }else{
       stuck++;
       if(archive){
          put_archive(archive,"%d %u %u",key,hn,tn);
          for(int i=0;i<10;i++)put_archive(archive," %d %d",left[i],cut[i]);
          put_archive(archive,"\n");
       }
       if(details&&stuck<3){
          printf("  active %u %u",hn,tn);
          for(int i=0;i<10;i++)printf(" %d/%d",left[i],1<<cut[i]);
          printf("\n");
       }
   }
}
int main(int argc,char **argv){
   init();
   budget=argc>1?(U)atoi(argv[1]):100000;
   ratio=argc>2?atoi(argv[2]):3;
   flag=argc>3?atoi(argv[3]):0;
   s2=argc>4?atoi(argv[4]):10;
   details=argc>5?atoi(argv[5]):0;
   if(argc>6){archive=open_archive(argv[6],"w");if(!archive)abort();}
   int base,group,ng;
   while(scanf("%d%d",&group,&ng)==2){
       if(group<0||group>=119||ng<1||ng>1024)abort();
       read_group();preprocess();forced_masks();
       for(int j=0;j<ng;j++){
          if(scanf("%d",&base)!=1||base<0||base>=1024)abort();
          key=group*1024+base;
          for(int i=0;i<10;i++)cut[i]=1,left[i]=(base>>i)&1;
          rebuild(H[0],0,0);rebuild(T[0],0,1);
          nodes=pruned=partial=pcut=tcut=empty=stuck=maxdepth=0;
          tree(0,10,0,0);
          if(archive)fflush(archive);
          printf("%d %d %llu %llu %llu %llu %llu %llu %llu %llu\n",
           group,base,nodes,pruned,partial,pcut,tcut,empty,stuck,maxdepth);
          fflush((void*)0);
       }
       fflush((void*)0);
   }
   if(archive && fclose(archive))abort();
   return 0;
}
