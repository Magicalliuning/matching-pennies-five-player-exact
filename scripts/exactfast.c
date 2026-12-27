/* Simultaneous monotone tie-family screen on a five-player, all-free K5.
   Each undetermined local tie is provisionally allowed in both colours.
   A cell is discarded only by a common linear upper bound on all corners. */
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
enum {D=27,N=1024,MAXT=60};
static A H[MAXT][N] __attribute__((aligned(64)));
static A T[MAXT][N] __attribute__((aligned(64)));
static int cut[10],left[10],pair[5][5],star[5][4],tie[30][4],idx[5][16];
static A must[2][N],where[30][2][64],nwhere[30][2];
static int ed[10][2],match[30];
static U nodes,pruned,partial,unres,budget,pcut,tcut,heavy,empty,stuck,maxdepth;
static int ratio,flag,details,s2;
static void init(void){
   int k=0;
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
      pair[i][j]=pair[j][i]=k;ed[k][0]=i;ed[k][1]=j;k++;
   }
   int th=0;
   for(int i=0;i<5;i++){
       k=0;
       for(int j=0;j<5;j++)if(i!=j)star[i][k++]=pair[i][j];
       for(int z=0;z<16;z++)if(__builtin_popcount(z)==2){
          idx[i][z]=th;match[th]=z;
          for(int b=0;b<4;b++)tie[th][b]=star[i][b];
          th++;
       }
   }
   if(th!=30)abort();
   for(int m=0;m<N;m++){
      A bit=0;int h=1,t=1;
      for(int i=0;i<5;i++){
         int z=0;for(int j=0;j<4;j++)z|=((m>>star[i][j])&1)<<j;
         int c=__builtin_popcount(z);
         h&=c>=2;t&=c<=2;
         if(c==2)bit|=1u<<idx[i][z];
      }
      must[0][m]=h?bit:~0u;must[1][m]=t?bit:~0u;
      for(int w=0;w<30;w++)if(bit>>w&1){
         if(h)where[w][0][nwhere[w][0]++]=m;
         if(t)where[w][1][nwhere[w][1]++]=m;
      }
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

static inline int detect(A *x,A *y,int dep){
   A h=x[N-1],t=y[0],s=1u<<dep;
   U raw=(U)139*s;
   if((U)1000*h<raw||(U)1000*t<raw)return 1;
   A dx=h-x[0],dy=t-y[N-1];
   if((U)1000*x[0]>=raw||(U)1000*y[N-1]>=raw)return 0;
   if(1000ull*((U)dy*x[0]+(U)dx*t)>=raw*(dx+dy))return 0;
   A q=(32*dy+(dx+dy)/2)/(dx+dy);
   U bar=(raw*32+999)/1000;
   if(x[0]*q+t*(32-q)<bar&&h*q+y[N-1]*(32-q)<bar&&maxlin(x,y,q,32-q,N)<bar)return 2;
   /* Exact intersection of admissible support slopes, scaled by 1000.
      Ratios use denominators <=2^26, so the cross-products fit in U. */
   U a=(U)1000*t-raw,b=t-x[0],c=raw-(U)1000*y[N-1],d=h-y[N-1];
   for(int m=1;m<N-1;m++){
       A u=x[m],v=y[m];
       if(1000ull*u>=raw){
           if(1000ull*v>=raw)return 0;
           U r=raw-1000ull*v,w=u-v;
           if(r*d<c*w){c=r;d=w;if(a*d>=b*c)return 0;}
       }else if(1000ull*v>=raw){
           U r=1000ull*v-raw,w=v-u;
           if(r*b>a*w){a=r;b=w;if(a*d>=b*c)return 0;}
       }
   }
   return a*d<b*c;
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
static int impossible(A hn,A tn){
    /* Four of the 64 assignments per table are inessential majority-on-three.
       Any fixed table in this four-element set is forbidden. */
    for(int i=0;i<5;i++){
       int z=((hn|tn)>>(i*6))&63;
       if(z!=63)continue;
       int val=(tn>>(i*6))&63;
       if(val==7||val==25||val==42||val==52)return 1;
    }
    return 0;
}
/* Choose a tie with large endpoint probability for both colours. */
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
       A bits=(((A)1<<30)-1)&~(hn|tn);
       while(bits){
          int j=__builtin_ctz(bits);
          bits&=bits-1;
          U a=l,b=l;
          for(int z=0;z<4;z++){
              int e=tie[j][z];U p=left[e],q=(1u<<cut[e])-p;
              if(match[j]>>z&1){a=(a*(p+1))>>cut[e];b=(b*p)>>cut[e];}
              else{a=(a*(q-1))>>cut[e];b=(b*q)>>cut[e];}
          }
          U val=a+b;
          if(flag==1){
             val=l;
             for(int z=0;z<4;z++){
                int e=tie[j][z];U p=left[e],q=(1u<<cut[e])-p;
                val=(val*((match[j]>>z&1)?p+1:q))>>cut[e];
             }
          }
          if(val>tmax){tmax=val;ti=j;}
       }
    }
    if(ti>=0&&(dep==D-1||ratio*tmax>=best)){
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
   if(detect(x,y,dep)){
        pruned++;
        if((hn|tn)+1!=(1u<<30))partial++;
        return;
   }
   int st;
   int k=choose(x,y,dep,hn,tn,&st);
   if(st&&dep<D-1){
       tcut++;
       rebuild(H[lev+1],hn|(1u<<k),0);
       memcpy(T[lev+1],T[lev],sizeof(T[lev]));
       tree(lev+1,dep,hn|(1u<<k),tn);
       if(nodes>=budget)return;
       memcpy(H[lev+1],H[lev],sizeof(H[lev]));
       rebuild(T[lev+1],tn|(1u<<k),1);
       tree(lev+1,dep,hn,tn|(1u<<k));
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
   int base;A h,t;
   while(scanf("%d%u%u",&base,&h,&t)==3){
       key=base;
       if(base<0||base>=1024||h&t)abort();
       for(int i=0;i<10;i++)cut[i]=1,left[i]=(base>>i)&1;
       rebuild(H[0],h,0);rebuild(T[0],t,1);
       nodes=pruned=partial=unres=pcut=tcut=heavy=empty=stuck=maxdepth=0;
       tree(0,10,h,t);
       if(archive)fflush(archive);
       printf("%d nodes %llu pruned %llu partial %llu bias %llu tie %llu invalid %llu deep %llu md %llu\n",
         base,nodes,pruned,partial,pcut,tcut,empty,stuck,maxdepth);fflush((void*)0);
   }
   if(archive && fclose(archive))abort();
   return 0;
}
