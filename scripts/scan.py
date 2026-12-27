#!/usr/bin/env python3
from itertools import product,permutations,combinations
from functools import cache
from collections import Counter,defaultdict
N=5;V=range(N)
E=tuple(combinations(V,2))
graphs=('020304121314','01020304121314','010203041234','0102132434','010203121434',
'01020304121324','01020312132434','0102030412131423','0102030412132434','010203041213142324','01020304121314232434')
def decode(g):
    return tuple((int(a),int(b)) for a,b in zip(g[::2],g[1::2]))

@cache
def choices(n,R,S):
    # A critical bit table on n free bits. R incident veto, S incident one-signal.
    if n==0:
        return () if R==S else (1 if R else 0,)
    N=1<<n
    out=[]
    for f in range(0,1<<N,2):
        v=lambda r:(f>>r)&1
        if not v(N-1): continue
        if not R and any(v(1<<i) for i in range(n)): continue
        if not S and any(not v(N-1-(1<<i)) for i in range(n)): continue
        if any(v(r)>v(r|1<<j) for r in range(N) for j in range(n)): continue
        if not all(any(v(r)<v(r|1<<j) for r in range(N)) for j in range(n)): continue
        out.append(f)
    return tuple(out)

def local(e,types,i):
    inc=[i in a for a in e]
    edges=[j for j,b in enumerate(inc) if b]
    F=tuple(j for j in edges if types[j]==0)
    R=tuple(j for j in edges if types[j]==1)
    S=tuple(j for j in edges if types[j]==2)
    return F,R,S
def autos(e):
    for p in permutations(V):
        ep=tuple(tuple(sorted((p[u],p[v]))) for u,v in e)
        if set(ep)==set(e):
            yield tuple(e.index(pair) for pair in ep)
def canon(t,G):
    for a in G:
        b=tuple(t[j] for j in a)
        if t>b or t>tuple((3-i)%3 for i in b):
            return False
    return True
def generate(e):
    G=list(autos(e))
    for types in product((0,1,2),repeat=len(e)):
        if not canon(types,G): continue
        hood=[local(e,types,i) for i in V]
        tables=[choices(len(f),bool(r),bool(s))for f,r,s in hood]
        if all(tables):
            yield types,hood,tables

def summary(e):
    out=[]
    for t,hood,tables in generate(e):
        num=1
        for q in tables:num*=len(q)
        out.append((''.join('.AB'[i] for i in t),num))
    print(''.join(map(str,sorted([sum(i in a for a in e) for i in V],reverse=True))),len(out),sum(c for _,c in out),out if len(out)<20 else out[:8])

if __name__=='__main__':
    for g in graphs:
        summary(decode(g))
