#!/usr/bin/env python3
"""Orbit representatives of the critical truth tables. Uses integer bitsets."""
from scan import decode,graphs,generate,autos,V
from itertools import product
from functools import cache
import sys

def stabilizer(e,t,hood,tabs):
    for perm in autos(e):
        vs=[]
        for i in V:
            # Edge j goes to edge perm[j].
            es=[e[perm[l]] for l,a in enumerate(e) if i in a]
            vs.append(next(iter(set.intersection(*(set(a) for a in es)))))
        for flip in (0,1):
            if any(t[perm[j]] != ((3-c)%3 if flip else c) for j,c in enumerate(t)):
                continue
            if not flip and all(perm[j]==j for j in range(len(e))):
                continue
            actions=[None]*5
            for i in V:
                v=vs[i]
                f=hood[i][0]
                g=hood[v][0]
                mapping={}
                for val in tabs[i]:
                    out=0
                    for z in range(1<<len(g)):
                        x=sum((((z>>g.index(perm[l]))&1)^flip)<<k for k,l in enumerate(f))
                        out |= (((val>>x)&1)^flip)<<z
                    if out not in tabs[v]:
                        raise ValueError("bad relabeling")
                    mapping[val]=out
                actions[v]=(i,mapping)
            yield actions

def canonf(vals,st):
    for a in st:
        for old,(j,d) in zip(vals,a):
            new=d[vals[j]]
            if new<old:return False
            if new>old:break
    return True

@cache
def make_local(n,h,tabs):
    F,R,S=h
    out={v:[0,0] for v in tabs}
    for k in range(1<<n):
        okH=all(k>>j&1 for j in R)
        okT=all(not(k>>j&1)for j in S)
        r=sum(((k>>j)&1)<<z for z,j in enumerate(F))
        for v in tabs:
            g=v>>r&1
            if okH and (not okT or g):out[v][0]|=1<<k
            if okT and (not okH or not g):out[v][1]|=1<<k
    return out

def generate_reps(index,typfilter=None):
    e=decode(graphs[index]);n=len(e)
    for num,(t,h,tabs) in enumerate(generate(e)):
        if not any(z!=1 for z in t):continue
        if typfilter is not None and not typfilter(num,t,h,tabs):continue
        st=tuple(stabilizer(e,t,h,tabs))
        local=tuple(make_local(n,z,p)for z,p in zip(h,tabs))
        J=(1<<(1<<n))-1
        for f in product(*tabs):
            if not canonf(f,st):continue
            H=T=J
            for i,v in enumerate(f):
                a,b=local[i][v]
                H &= a
                T &= b
            if H&T:raise ValueError('overlap')
            yield (num,t,f,H,T)
def line(idx,n,H,T):
    size=1<<n
    b=bytearray(b'0'*size)
    for v,c in ((H,49),(T,50)):
        while v:
            k=(v & -v).bit_length()-1
            b[k]=c
            v^=1<<k
    return '%d %d %s'%(idx,n,b.decode('ascii'))
if __name__=='__main__':
    r=int(sys.argv[1])
    n=len(graphs[r])//2
    threshold=int(sys.argv[2]) if len(sys.argv)>2 else 0
    counts={}
    for j,(num,t,f,H,T) in enumerate(generate_reps(r,lambda a,b,c,d: a>=threshold)):
        counts[num]=counts.get(num,0)+1
        print(line(1000000*r+j,n,H,T))
    print('classes',len(counts),'reps',sum(counts.values()),'max',max(counts.values()),file=sys.stderr)
