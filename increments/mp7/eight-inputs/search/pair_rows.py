from colour_count import *
def local(d):
 full=(1<<d)-1
 for h in masks[d]:
  for g in masks[d]:
   if (h&g)!=h:continue
   if not all(any(((h>>(x|(1<<i)))&1)>((g>>x)&1)for x in range(1<<d) if not (x>>i&1)) for i in range(d)):continue
   colours=tuple((not(h>>(full^(1<<i))&1))+2*((g>>(1<<i))&1)for i in range(d))
   yield colours,h,g
def frontier(d):
 D={}
 for label,h,g in local(d):
  lst=D.setdefault(label,[])
  if any(h&u==h and g&v==v for u,v in lst):continue
  D[label]=[(u,v)for u,v in lst if not(h&u==u and g&v==g)]+[(h,g)]
 return D
if __name__=='__main__':
 for d in [2,3,4]:
  L=list(local(d));D=frontier(d)
  print(d,len(L),len(D),sum(map(len,D.values())),Counter(map(len,D.values())))
  assert all(3 not in x for x,h,g in L)
