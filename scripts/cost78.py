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
K=F(867,1000)
Y=F(84,100)
lp=mul([2*K],add(powr(P,2),[Y]))
rp=mul([1+Y,0,1],add(mul(N,powr(P,3)),[Y*Y]))
print('last',proof(sub(lp,rp),F(0),F(2,5)))
print('coefficients',*[str(v) for v in bernstein(sub(lp,rp),F(0),F(2,5))])
def check(h,m):
    if not h:raise ValueError(m)
check((1-Y)==F(2,5)**2,'domain')
def step(z):
    J=2*(1-z)-max(F(0),F(218,100)-3*z)**2/4
    return (J+z*(1-z)/(1+z)-F(1,224))/24
def bound(z):
    return min(F(1,25),step(F(1,5)),step(F(z,100)))
def up(x):
    return x-x*x/2+x**3/3
Y=F(4,5)
lp=mul([F(17,10)],add(powr(P,2),[Y]))
rp=mul([1+Y,0,1],add(mul(N,powr(P,3)),[Y*Y]))
print('second',proof(sub(lp,rp),F(0),F(1,2)))
T=F(39,50)
for pcs,m in [([86],79),([72],80),([60,60],83),([47,47],83),([72]*3,83),([61,61],83),([47,47,81],85),([47,47,67],87),([60]*3,87)]:
    margin=sum(map(bound,pcs))-up(F(m-78,78))
    print(pcs,m,margin)
    check(isinstance(margin,F) and margin>0,pcs)
a=F(29,100)
check(3*a+2*a*a/(1+2*a*a)>1,'three')
check(F(13,15)+F(8,53)>1,'mixed')
check(F(89,100)**2/T-1<F(45,2400),'disjoint')
check(F(89,100)*F(87,100)<T,'disjoint other')
check(F(93,100)*F(83,100)<T,'star')
check(F(7,25)>up(1/T-1),'large')
check(F(1,2)**3<T**8,'one')
check(F(5,8)*F(87,100)**2<T**3,'three')
check(F(155,200)<T,'light three')
check(F(55,100)*3/2<F(15,16)**2,'projection')
check(F(15,16)*F(89,100)*F(93,100)<T,'two pairs A')
check(F(15,16)*F(91,100)**2<T,'two pairs B')
check(F(89,100)*K<T,'one pair A')
check(F(91,100)*F(85,100)<T,'one pair B')
check(F(85,100)**5<T**3,'light five')
print('closed')
