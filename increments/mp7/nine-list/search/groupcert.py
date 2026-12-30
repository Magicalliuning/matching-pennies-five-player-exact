from pathlib import Path
import re,sys,itertools
from collections import Counter,defaultdict
from functools import lru_cache
d=Path(__file__).parent/'inputs'
N=int(sys.argv[1]); D=1<<N
E=list(itertools.combinations(range(5),2))[1:]+([(0,1)]if N==10 else [])
L=[tuple(j for j,e in enumerate(E) if v in e)for v in range(5)]
B=(1<<D)-1
@lru_cache(None)
def bit(i):
 return B//((1<<(1<<i))+1)
@lru_cache(None)
def expand(i,m):
 y=0
 for x in range(D):
  k=sum(((x>>j)&1)<<u for u,j in enumerate(L[i]))
  if (m>>k)&1:y|=1<<x
 return y
def pin(m,i,b):
 if b:
  t=m&(B^bit(i))
  return t|t>>(1<<i)
 t=m&bit(i)
 return t|t<<(1<<i)
def sync(m,i,j):return (pin(m,j,1)&(B^bit(i)))|(pin(m,j,0)&bit(i))
def close(h,x):
 for i in range(N):
  if not((x>>i)&1):h=pin(h,i,1)
 return h
def free(H,T,V):
 return not any(close(H,v)&T for v in V)
defs=defaultdict(list)
outs=[]
p={}
data=[q.split() for q in (d/('atlas9.txt' if N==9 else 'atlasB10.txt')).read_text().splitlines()]
for line in (d/f'cover{N}.txt').read_text().splitlines():
 row,*proof=line.split(maxsplit=1)
 if row in p:raise ValueError
 ix=int(row)
 p[row]=proof[0]
 if proof[0]=='*':continue
 if '.merge' in proof[0]:
  outs.append(ix)
  continue
 i,j,r=proof[0].split(maxsplit=2);i,j=int(i),int(j)
 V=tuple(map(int,re.findall(r'\d+',r)))
 H=T=B
 for q in range(5):
  H&=expand(q,int(data[ix][2*q+2]))
  T&=B^expand(q,int(data[ix][2*q+3]))
 A,C=sync(H,i,j),sync(T,i,j)
 assert free(A,C,V),(ix,V)
 groups=defs[i,j,V]
 for z in groups:
  if free(z[0]|A,z[1]|C,V):
   z[0]|=A;z[1]|=C;z[2].append(ix);break
 else:groups.append([A,C,[ix]])
print('N, total, merge, direct types, refined classes',N,len(data),len(outs),len(defs),sum(map(len,defs.values())))
print('class sizes', Counter(min(20,len(z[2])) for g in defs.values()for z in g))
with (d/f'groups{N}.txt').open('w')as dst:
 for (i,j,V),G in defs.items():
  for H,T,ids in G:
   print(i,j,*V,hex(H),hex(T),*ids,file=dst)
