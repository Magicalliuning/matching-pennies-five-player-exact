#!/usr/bin/env python3
"""Exact Bernstein certificates on [0,1/2]. Only integers and fractions."""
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
K=F(83,100)
Y=F(79,100)
lp=mul([2*K],add(powr(P,2),[Y]))
rp=mul([1+Y,0,1],add(mul(N,powr(P,3)),[Y*Y]))
print('last',proof(sub(lp,rp),F(0),F(1,2)))
print('coefficients',*[str(v) for v in bernstein(sub(lp,rp),F(0),F(1,2))])
s,L=F(41,200),F(17,23)
v=F(391,1600)
t=v/6*(1-s)*(1+L*min((1-s)/(2+L*(1+s)),(1+s)/(4+L*(2-s))))
print('mean',t,t-F(3,80))
if not (t>=F(3,80)):raise ValueError("rational check failed: t>=F(3,80)")
if not (F(4,5)/24+F(5,24)*F(3,20)**2>F(3,80)):raise ValueError("rational check failed: F(4,5)/24+F(5,24)*F(3,20)**2>F(3,80)")
x=F(17,83)
if not (x-x**2/2+x**3/3<F(3,16)):raise ValueError("rational check failed: x-x**2/2+x**3/3<F(3,16)")
if not (F(4,83)<3*F(45,100)/24):raise ValueError("rational check failed: F(4,83)<3*F(45,100)/24")
if not (2*F(31,100)+F(1,64)/F(31,100)**2<F(79,100)):raise ValueError("rational check failed: 2*F(31,100)+F(1,64)/F(31,100)**2<F(79,100)")
if not (F(1,64)<F(29,100)**3):raise ValueError("rational check failed: F(1,64)<F(29,100)**3")
if not (F(4,83)<2*F(62,100)/24):raise ValueError('triangle')
if not (F(91,100)**2<K):raise ValueError('intersection')
if not (F(1,2)<K**3):raise ValueError('singleton')
if not (F(1,1)-Y<F(1,2)**2):raise ValueError('interval')
print('closed')
