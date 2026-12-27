#!/usr/bin/env python3
"""Integer proof for the strong-pair interpolation, exponent 3/5."""
from math import isqrt
from functools import lru_cache
from collections import Counter
Q=1<<22
stats=Counter()
@lru_cache(None)
def high_power(x):
    # ceil Q * (x/Q)^(16/5)
    lo,hi=0,Q
    w=x**16
    while lo<hi:
        mid=(lo+hi)//2
        if mid**5*Q**11>=w:hi=mid
        else:lo=mid+1
    return hi
def test(u,v,r,s,h,k):
    # p in [u,v], a in [r,s], c in [h,k]. b=1-a-c.
    # Strong requires 4pq b² > 17/40.
    if r+h>=Q or 160*v*(Q-v)*(Q-r-h)**2<=17*Q**4:return 'weak'
    # AM-GM after normalizing the two factors separately
    if s**5*Q**11<=32*u**16 and k**5*Q**11<=32*(Q-v)**16:return 'amgm'
    s=min(s,Q-h)
    k=min(k,Q-r)
    P=v*v
    R=(Q-u)**2
    A=P*(Q-h)**2+(Q*Q-P)*s*s
    B=R*(Q-r)**2+(Q*Q-R)*k*k
    if 10000*A*B<=441*Q**8:return 'low'
    # normalized by 4^(16/5), both exponents compared after raising to 5
    P=high_power(v)
    R=high_power(Q-u)
    A=P*(Q-h)**2+(Q-P)*s*s
    B=R*(Q-r)**2+(Q-R)*k*k
    if 4**16*(A*B)**5<=Q**30:return 'power'
    return ''
def walk(x,depth):
    stats['nodes']+=1
    stats['depth']=max(depth,stats['depth'])
    name=test(*x)
    if name:
        stats[name]+=1
        return
    if depth>=56:
        print('unresolved',x,'scale',Q)
        raise SystemExit(1)
    j=max((0,2,4),key=lambda i:x[i+1]-x[i])
    y=x.copy()
    y[j]=x[j+1]=(x[j]+x[j+1])//2
    walk(x,depth+1)
    walk(y,depth+1)
walk([0,Q//2,0,Q,0,Q],0)
print('complete',sorted(stats.items()))
