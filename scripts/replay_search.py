#!/usr/bin/env python3
"""Replay the values of all logged five-player profiles (no search logic reused)."""
from itertools import combinations, product
from fractions import Fraction
from pathlib import Path
from sys import argv

def need(ok, name):
    if not ok:
        raise ValueError(name)

E=tuple(combinations(range(5),2))
D=64**10
def replay(p,f):
    need(len(p)==10 and all(0<=a<=64 for a in p),'bias')
    need(len(f)==5 and all(0<=a<2**16 for a in f),'truth table')
    H=T=0
    for x in product((0,1),repeat=10):
        mass=1
        stars=[0]*5
        for (i,j),a,b in zip(E,p,x):
            mass*=a if b else 64-a
            if b:
                stars[i]+=1<<(j-1)
                stars[j]+=1<<i
        h=sum((m>>s)&1 for s,m in zip(stars,f))
        if h==0:
            T+=mass
        if h==5:
            H+=mass
    return H,T

def connected(p,f):
    hood=[{i} for i in range(5)]
    for k,(i,j) in enumerate(E):
        if p[k] in (0,64):
            continue
        def reads(u):
            others=[a for a,e in enumerate(E) if u in e]
            for row in product((0,1),repeat=4):
                if any((p[l]==64*(1-b)) for l,b in zip(others,row)):
                    continue
                x=sum(b<<m for m,b in enumerate(row))
                y=x^(1<<others.index(k))
                if (f[u]>>x&1)!=(f[u]>>y&1):
                    return True
            return False
        if reads(i) and reads(j):
            hood[i].add(j)
            hood[j].add(i)
    seen={0}
    for _ in range(4):
        seen=set.union(*(hood[i] for i in seen))
    return len(seen)==5

def check(rows, verbose):
    need(rows[-1]=='runs 10000 connected 436 436','run metadata')
    need(len(rows)==10,'record count')
    best=[(-1,-1)]*4
    records={}
    for line in rows[:-1]:
        s=line.split()
        need(len(s)==25 and s[0:9:2]==['step','mode','H','T','p'] and s[19]=='masks','format')
        r,m,h,t=map(int,s[1:8:2])
        need(0<=r<10000 and 0<=m<=3,'index')
        p,f=list(map(int,s[9:19])),list(map(int,s[20:]))
        need((h,t)==replay(p,f),'mass')
        if m>=2:
            need(connected(p,f),'connectivity')
        v=(h*t,min(h,t)) if m%2==0 else (min(h,t),h*t)
        need(v>best[m],'order')
        best[m]=v
        records[m]=(r,h,t)
        need(min(h,t)*10**23<13907686438003851829594*D,'revisit potential counterexample')
    need(len(records)==4,'mode coverage')
    if verbose:
        for m in sorted(records):
            r,h,t=records[m]
            print('mode',m,'start',r,'H',Fraction(h,D),'T',Fraction(t,D),'min',Fraction(min(h,t),D))

if __name__=='__main__':
    z=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('search.log')
    rows=z.read_text().splitlines()
    check(rows, True)
    for pos,new in [(1,'-1'),(3,'4'),(5,'1'),(7,'1'),(9,'65'),(24,'0'),(19,'x')]:
        bad=rows[:]
        s=bad[0].split()
        s[pos]=new
        bad[0]=' '.join(s)
        try:
            check(bad,False)
        except ValueError:
            print('rejected alteration at word',pos)
        else:
            raise RuntimeError('accepted alteration')
