#!/usr/bin/env python3
"""Outward integer bounds for the local dichotomy including eta+gamma. No external modules."""
from math import isqrt
from collections import Counter
Q=1<<20
stats=Counter()
def sharper(t,u,c,d,e,f,a,b,C):
    X=Q*Q
    Z=C+isqrt((11*Q*Q+99)//100-C*Q+C*C)+1
    L=(4*u*(X-u)*d*f+Q**5-1)//Q**5
    Nlo=4*t*(Q-2*b)*c*e//Q**4
    Nhi=(4*u*(Q-2*a)*d*f+Q**4-1)//Q**4
    def piece(r,m,s,h,i):
        Rl=Q-(2*u*h+X-1)//X
        Rh=Q-2*t*s//X
        U=Q-2*(Q-b)*r//Q
        M=Rl*Rl-min((11*X+199)//200,(Z*Z+1)//2)-Q*L
        if U<=0:return (2*Nlo*Rl*U)//Q+1-(M*U*U//X if M>=0 else M*min((22*X+99)//100,2*Z*Z)//X)
        if M<=0:return (2*Nhi*Rh*U)//Q+1-M*min((22*X+99)//100,2*Z*Z)//X
        if Nhi*Rh*Q>=M*U:return (2*Nhi*Rh*U)//Q+1-(M*U*U)//X
        return (Nhi*Rh)**2//M+1
    W=(Q-C)**2-Nlo*Nlo+piece(c,d,e,f,1)+piece(e,f,c,d,2)
    return isqrt(max(0,W))+1
def limit(a,b,c,d,e,f):
    # p in [a,b] <= 1/2, m in [c,d], n in [e,f], m>=n.
    if f> d:f=d
    if c< e:c=e
    if c>d or e>f:return 'order'
    if 100*d<=29*Q and 100*d*d<=18*Q**2:
        if 100*d*(Q+d)<=42*Q**2:return 'small'
    if 25*a>=12*Q and 50*e>=49*Q:return 'large'
    # T=p(1-p), C=2T B, z lower from marginals <= 1-(1-p)m
    t,u=a*(Q-a),b*(Q-b)
    B=min(Q*(i+j)-2*i*j for i in (c,d)for j in (e,f))
    if 400*u*d*d<=18*Q**4 and 400*u*d<=29*Q**3:
        if 400*u*d*(Q+d)<=42*Q**4:return 'analytic'
    C=2*t*B//(Q**3)
    lo=[max(2*(Q-b)*h-Q*Q,0)//Q for h in (c,e)]
    z=isqrt((lo[0]**2+lo[1]**2)//2)
    loss=max(z*z//Q,C-(C*C+Q-1)//Q+max(0,z-C)**2//Q)
    if z>=C:loss=max(loss,z*z//Q+C*(Q-z)//(Q+z))
    D=Q-loss
    if 100*D<=89*Q:return 'excluded'
    zmax=C+isqrt((11*Q*Q+99)//100-C*Q+C*C)+1
    if 4*40*t*e*e>17*Q**4:
        return 'strong'
    if b-a<=Q//32:
        if True:
            R=Q-(2*u*f+Q*Q-1)//(Q*Q)
            S=Q-(2*u*d+Q*Q-1)//(Q*Q)
            N=4*t*(Q-2*b)*c*e//Q**4
            Z2=min((11*Q*Q+99)//100,zmax*zmax)
            B2=(Q-C)**2-N*N+(max(0,2*Q*(Q-C)+Z2-4*R*S)*Z2+Q**2-1)//Q**2-2*N*(R*lo[0]+S*lo[1])//Q
            if Q*Q>2*(Q-b)*e:B2=max(B2,(Q-C+(max(0,Q-2*(Q-b)*c//Q)*max(0,Q-2*(Q-b)*e//Q)+Q-1)//Q)**2)
            D=min(D,isqrt(max(0,B2))+1)
            if 100*D<=89*Q:return 'neg-ex'
            if 4*40*t*e*e>17*Q**4:return 'neg-strong'
        D=min(D,sharper(t,u,c,d,e,f,a,b,C))
        if 100*D<=89*Q:return 'quad-ex'
        if 4*40*t*e*e>17*Q**4:return 'quad-strong'
        # exact 1-coordinate maximization via a short bisection
        X=Q**2
        R=Q-(2*u*f+X-1)//X
        S=Q-(2*u*d+X-1)//X
        N=4*t*(Q-2*b)*c*e//Q**4
        Rhi=Q-2*t*e//X
        Shi=Q-2*t*c//X
        Nhi=(4*u*(Q-2*a)*d*f+Q**4-1)//Q**4
        U=Q-2*(Q-b)*c//Q
        W=Q-2*(Q-b)*e//Q
        low=2*a*c//Q-Q
        top=U
        step=Q//64
        for v in range(low,top+1,step):
            w=min(top,v+step)
            base=max(v*v,w*w)
            # d² = A²-(Rx-N)²+2(Lx+SN)y-(S²-x²)y²
            Lhi=(4*u*(X-u)*d*f+Q**5-1)//Q**5
            Llo=4*t*(X-t)*c*e//Q**5
            offset=max(0,N*Q-max(R*w,Rhi*w),min(R*v,Rhi*v)-Nhi*Q)
            E=max(abs(min(Lhi*v,Llo*v)+S*N),abs(max(Lhi*w,Llo*w)+Shi*Nhi))
            if S*S<=base or 100**2*((Q-C)**2-offset**2//X+E**2//(S*S-base)+1)>89**2*X:break
        else:return 'slice-ex'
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
