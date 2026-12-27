#!/usr/bin/env python3
"""Outward integer bounds for the local dichotomy. No external modules."""
from math import isqrt
from collections import Counter
Q=1<<20
stats=Counter()
def limit(a,b,c,d,e,f):
    # p in [a,b] <= 1/2, m in [c,d], n in [e,f], m>=n.
    if f> d:f=d
    if c< e:c=e
    if c>d or e>f:return 'order'
    if 12*d<=7*Q:return 'small'
    if 25*a>=12*Q and 20*e>=19*Q:return 'large'
    # T=p(1-p), C=2T B, z lower from marginals <= 1-(1-p)m
    t,u=a*(Q-a),b*(Q-b)
    B=min(Q*(i+j)-2*i*j for i in (c,d)for j in (e,f))
    C=2*t*B//(Q**3)
    lo=[max(2*(Q-b)*h-Q*Q,0)//Q for h in (c,e)]
    z=isqrt((lo[0]**2+lo[1]**2)//2)
    loss=max(z*z//Q,C-(C*C+Q-1)//Q+max(0,z-C)**2//Q)
    if z>=C:loss=max(loss,z*z//Q+C*(Q-z)//(Q+z))
    D=Q-loss
    if 10*D<=9*Q:return 'excluded'
    zmax=C+isqrt((Q*Q+9)//10-C*Q+C*C)+1
    V=max(81*Q*Q//100,Q*Q-2*zmax*zmax)
    if 100*u*d*d<=11*Q**4 and 4*u*d*Q**3<=V*(Q**4-D**4):
        return 'weak'
    if 8*t*e*e>Q**4 and 4*t*c*e>=D**4:
        return 'strong'
    return ''
def walk(a,b,c,d,e,f,depth):
    stats['nodes']+=1
    stats['depth']=max(depth,stats['depth'])
    s=limit(a,b,c,d,e,f)
    if s:stats[s]+=1;return
    if depth>=47:
        print('unresolved',a,b,c,d,e,f,'scale',Q)
        raise SystemExit(1)
    dims=[b-a,d-c,f-e]
    j=max(range(3),key=dims.__getitem__)*2
    x=[a,b,c,d,e,f]
    y=x.copy()
    y[j]=x[j+1]=(x[j]+x[j+1])//2
    walk(*x,depth+1)
    walk(*y,depth+1)
walk(0,Q//2,0,Q,0,Q,0)
print('complete',sorted(stats.items()))
