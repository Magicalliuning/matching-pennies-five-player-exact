#!/usr/bin/env python3
"""Exact Bernstein certificates on [0,13/25]. Only integers and fractions."""
from fractions import Fraction as F
from math import comb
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
    z=[0]*(n+1)
    for j,h in enumerate(p):
        if h:
            r=mul(powr([a,b],j),[comb(n-j,i) for i in range(n-j+1)])
            z=[x+h*y for x,y in zip(z,r)]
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
G=[F(9,25)]
E=[F(23,100)]
def check(i,u,v,k):
    # u/v describes the variance fraction.  L=(1-z)/(1+z)
    # F^2 <= A(1 - L (u/v)(1-u/v)/(1+L u/v)) = R/T
    T=mul(v,add(mul(P,v),mul(N,u)))
    R=mul(A,sub(T,mul(N,mul(u,sub(v,u)))))
    H=sub(mul(powr(T,6),powr(sub(A,G),k)),mul(powr(R,6),powr(A,k)))
    print(i,proof(H,F(0),F(13,25)))
check('first',G,mul([2],P),1)
check('second',G,P,2)
check('last',add(G,E),A,2)
print('closed')
