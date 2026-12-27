#!/usr/bin/env python3
"""Exact Bernstein certificate on [0,2/5] and fixed-order checks. Only integers and fractions."""
from fractions import Fraction as F
def add(p,q):
    return [x+y for x,y in zip(p+[0]*len(q),q+[0]*len(p))]
def mul(p,q):
    z=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            z[i+j]+=x*y
    return z
def powr(p,n):
    z=[1]
    for i in range(n):z=mul(z,p)
    return z
def sub(p,q):return add(p,mul([-1],q))
def bernstein(p,a,b):
    # Exact coefficients of (1+t)^n p((a+bt)/(1+t)), t >= 0.
    n=len(p)-1
    # Horner on the polynomial homogenization
    z=[p[-1]]
    power=[1]
    for j in range(n-1,-1,-1):
        power=mul(power,[1,1])
        z=mul(z,[a,b])
        z=[x+p[j]*y for x,y in zip(z,power)]
    return z
def proof(p,a,b,depth=0):
    if min(bernstein(p,a,b))>=0:return 1,depth
    if depth>=16:raise ValueError((a,b))
    m=(a+b)/2
    x,y=proof(p,a,m,depth+1)
    z,t=proof(p,m,b,depth+1)
    return x+z,max(y,t)
A=[1,0,-1]
P=[1,1]
N=[1,-1]
K=F(87,100)
Y=F(84,100)
lp=mul([2*K],add(powr(P,2),[Y]))
rp=mul([1+Y,0,1],add(mul(N,powr(P,3)),[Y*Y]))
print('last',proof(sub(lp,rp),F(0),F(2,5)))
print('coefficients',*[str(v) for v in bernstein(sub(lp,rp),F(0),F(2,5))])
def check(h,m):
    if not h:raise ValueError(m)
check((1-Y)==F(2,5)**2,'domain')
def step(z):
    return (2*(1-z)-max(F(0),F(218,100)-3*z)**2/4)/24
def bound(z):
    return min(F(1,25),step(F(1,5)),step(F(z,100)))
def up(x):
    return x-x*x/2+x**3/3
for z in (47,49,55,60,66,81,83):
    print('cost',z,bound(z))
for name,pcs,m in [
 ('small-double',[47,47],83),('small-ordinary',[83]*3,83),
 ('small-exception',[66]*2,83),('medium-double',[47,47,81],87),
 ('medium-ordinary',[60]*3,87),('high-double',[47,47,55],89),
 ('high-ordinary',[49]*3,89)]:
    margin=sum(map(bound,pcs))-up(F(m-80,80))
    check(isinstance(margin,F),'fraction required')
    print(name,margin)
    check(margin>0,name)
T=F(4,5)
check(F(89,100)**2<T,'star')
check(F(96,100)*F(83,100)<T,'disjoint')
check(F(7,25)>up(F(1,4)),'large k')
check(F(1,2)<T**3,'singleton')
check(F(5,8)*F(89,100)**2<T**3,'triangle')
check((1+F(47,100))/2<T,'light triangle')
check(K**5<T**3,'five')
print('closed')
