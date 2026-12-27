#!/usr/bin/env python3
"""Generate an integer-only enclosure of the proposed odd-team benchmark."""
from fractions import Fraction as Q
import json

def residual(s,d,m):
    return s**3 * (2*s*s)**m - (d-s)**2 * (d+2*s) * ((d-s)*(d+2*s))**m

def row(m):
    d = 10**27
    lo, hi = 0, d
    while hi-lo > 1:
        j = (hi+lo)//2
        if residual(j,d,m) < 0:
            lo = j
        else:
            hi = j
    x, y = Q(lo,d), Q(hi,d)
    p = lambda t: 2*t*t/(1+t)
    h = x**3 * p(x)**m
    upper = y**3 * p(y)**m
    scale = 10**23
    out = dict(m=m, denominator=d, x_lower=lo, x_upper=hi,
               value_scale=scale, lower_units=int(h*scale),
               upper_units=int(upper*scale)+1)
    if m==1:
        a,b = x**3, (1-x)**2*(1+2*x)
        q = b/(a+b)
        out['one_pair'] = dict(team_p=[q.numerator,q.denominator],
                               devil_heads=[q.numerator,q.denominator],
                               payoff=[(a*q).numerator,(a*q).denominator])
    return out

if __name__=='__main__':
    rows = [row(m) for m in (1,2,3,4,8,16,32)]
    print(json.dumps({'schema':'odd-benchmark/1','rows':rows},indent=2))
