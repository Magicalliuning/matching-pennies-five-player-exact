#!/usr/bin/env python3
"""Compile forced K5 types and canonical half-boxes to unresolved table columns."""
from itertools import product
from scan import generate, E, autos
from genstats import has_square
import sys

def need(ok, tag):
    if not ok: raise ValueError(tag)
def two_colours(t):
    mixed=set()
    for i in range(5):
        cs={c for c,e in zip(t,E) if i in e}
        if 1 in cs and 2 in cs: mixed.add(i)
    return any(c and u in mixed and v in mixed for c,(u,v) in zip(t,E))
def halfboxes(t):
    # The action on the biases is independent of the critical local tables.
    group=[(p,b) for p in autos(E) for b in (0,1)
           if all(t[p[j]]==((3-c)%3 if b else c) for j,c in enumerate(t))]
    A=sum(1<<j for j,c in enumerate(t) if c==1)
    B=sum(1<<j for j,c in enumerate(t) if c==2)
    for x in range(1024):
        if A&~x and B&x:continue
        def image(p,b):
            return sum((((x>>a)&1)^b)<<j for j,a in enumerate(p))
        if all(x<=image(p,b) for p,b in group):
            yield x
def compile_vertex(i,h,tab,offset):
    F,R,S=h
    inc=[j for j,e in enumerate(E) if i in e]
    def value(z,f):
        b=lambda j:(z>>inc.index(j))&1
        if not all(b(j) for j in R): return 0
        if any(b(j) for j in S): return 1
        return (f>>sum(b(j)<<k for k,j in enumerate(F)))&1
    codes=[];columns=[]
    for z in range(16):
        v=tuple(value(z,f) for f in tab)
        if min(v)==max(v):codes.append(v[0]);continue
        if v not in columns:columns.append(v)
        codes.append(2+offset+columns.index(v))
    m=len(columns)
    need(m<=6,'too many local decisions')
    choices={sum(v[b]<<k for k,v in enumerate(columns)) for b in range(len(tab))}
    need(len(choices)==len(tab),'two valid tables collapsed')
    for r in range(1<<m):
        vec=[code if code<2 else (r>>(code-2-offset))&1 for code in codes]
        need(all(vec[z]<=vec[z|1<<k] for k in range(4) for z in range(16)), 'nonmonotone relaxation')
        if r in choices:
            need(any(all(value(z,f)==vec[z] for z in range(16)) for f in tab),'decoding')
    return m,sum(1<<x for x in choices),codes
def describe(j,t,h,ts):
    payload=[];offset=0
    for i in range(5):
        m,v,codes=compile_vertex(i,h[i],ts[i],offset)
        payload.extend([m,v]+codes)
        offset+=m
    need(offset<=30,'overflow decisions')
    shapes=list(halfboxes(t))
    return [j,len(shapes)]+payload+shapes
def generate_types():
    for j,(t,h,ts) in enumerate(generate(E)):
        if has_square(t) or two_colours(t):continue
        yield j,t,describe(j,t,h,ts)
if __name__=='__main__':
    lo=int(sys.argv[1]) if len(sys.argv)>1 else 1
    hi=int(sys.argv[2]) if len(sys.argv)>2 else 119
    n=count=0
    for j,t,row in generate_types():
        if lo<=j<hi:
            print(*row)
            n+=1;count+=row[1]
    print('types',n,'half-boxes',count,file=sys.stderr)
