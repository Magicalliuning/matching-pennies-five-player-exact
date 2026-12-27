#!/usr/bin/env python3
"""Menus and symmetry representatives of the D=13 five-player subcase."""
import sys
from scan import E,local,choices,autos
from sparsegen import rows,edge,need
from collections import Counter
from itertools import product

def encode(t):
    E9=E[1:]
    menus=[]
    shift=0
    for i in range(5):
        I=tuple(j for j,e in enumerate(E9)if i in e)
        F,R,S=local(E9,t,i)
        tabs=choices(len(F),bool(R),bool(S))
        need(bool(tabs),'empty menu')
        def bit(z,j):return z>>I.index(j)&1
        def action(z,f):
            if any(not bit(z,j)for j in R):return 0
            if any(bit(z,j)for j in S):return 1
            return f>>sum(bit(z,j)<<k for k,j in enumerate(F))&1
        cols=[];codes=[]
        for z in range(16):
            a=tuple(action(z,f)for f in tabs)
            if min(a)==max(a):codes.append(a[0]);continue
            if a not in cols:cols.append(a)
            codes.append(2+shift+cols.index(a))
        w=len(cols)
        need(w<=6,'width')
        allow={sum(v[k]<<j for j,v in enumerate(cols))for k in range(len(tabs))}
        need(len(allow)==len(tabs),'table collision')
        for a in range(1<<w):
            out=tuple(v if v<2 else (a>>(v-2-shift))&1 for v in codes)
            need(all(out[z]<=out[z|1<<j]for z in range(16)for j in range(4)),'not monotone')
            if a in allow:
                need(any(all(action(z,f)==out[z]for z in range(16)) for f in tabs),'menu')
        menus.extend([w,sum(1<<a for a in allow)]+codes)
        shift+=w
    need(shift<=30,'overflow')
    return menus

def halfboxes(t):
    G=[(p,b) for p in autos(E[1:])for b in (0,1)
       if all(t[p[j]]==((3-c)%3 if b else c) for j,c in enumerate(t))]
    A=sum(1<<j for j,c in enumerate(t)if c==1)
    B=sum(1<<j for j,c in enumerate(t)if c==2)
    for m in range(512):
        if A&~m and B&m:continue
        def image(p,b):return sum((((m>>e)&1)^b)<<j for j,e in enumerate(p))
        if all(m<=image(p,b)for p,b in G):yield m
def generate(path):
    group=Counter()
    with open(path)as stream:
        for i,line in enumerate(stream):
            j,name,k,d,tag,truth=line.split()
            need(int(j)==i and (k,d)==('5','9')and name.startswith('5/020304121314232434/-/-/'+tag+'/'),'input')
            group[tag]+=1
    need(sum(group.values())==26657,'number')
    for num,(name,cnt) in enumerate(group.items()):
        t=tuple(map(int,name))
        m=list(halfboxes(t))
        need(m,'empty masks')
        yield num,cnt,name,m,encode(t)
if __name__=='__main__':
    for num,cnt,name,m,tab in generate(sys.argv[1]):
        print(num,cnt,name,len(m),*tab,*m)
        print(num,cnt,name,len(m),file=sys.stderr)
