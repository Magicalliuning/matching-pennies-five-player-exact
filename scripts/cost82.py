#!/usr/bin/env python3
"""Rational partition of delta and the remaining inequalities for 41/50."""
from fractions import Fraction as F
def require(h,label):
    if not h:raise ValueError(label)
def lower(a,l,r):
    # Lower bound on (1) of Gap83 including delta^2/4.
    A=1-r*r
    L=(1-r)/(1+r)
    s=a/A
    if s>=1:return l*l/4
    return (A-a)/24*(1+L*min((1-s)/(2+L*(1+s)),(1+s)/(4+L*(2-s)))) + l*l/4
def prove(a,k):
    # delta >= 1/2 uses delta^2/4 alone.
    require(k<F(1,16),'large delta')
    D=1000
    best,i=min((lower(a,F(i,D),F(i+1,D)),i)for i in range(D//2))
    print('projection',a,'target',k,'argmin cell',i,'/',D,'margin',best-k)
    require(best>k,('projection',a))
def up(x):
    return x-x*x/2+x**3/3
b=F(41,50)
c=F(1,25)
d=F(198,10000)
e=F(27,1000)
prove(F(20,100),c)
prove(F(57,100),d)
prove(F(42,100),e)
require(5*c>up(1/b-1),'all light')
require(3*d>up(F(5,82)),'one edge at each outside vertex')
require(2*e+F(19,2400)>up(F(5,82)),'two edges')
require(F(90,100)**2<b,'intersection')
require(1-F(24,82)>F(43+26,100),'star')
require(F(16+26,100)<1-F(24,82),'star two light')
require(F(5,8)*F(90,100)**2<b**3,'triangle internal edge')
require((1+F(42,100))/2<b,'light triangle')
require(F(1,2)<b**3,'singleton')
print('closed')
