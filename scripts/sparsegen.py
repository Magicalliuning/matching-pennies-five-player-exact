#!/usr/bin/env python3
"""Enumerate minimal mixed odd components with at least four vertices of degree >=3.
D=2*edge_count-vertex_count. No floating point arithmetic."""
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import sys
from scan import choices
from orbits import canonf

def need(test,why):
    if not test:raise ValueError(why)
def edge(i,j):return (i,j) if i<j else (j,i)
def forest(h,B):
    lab=list(range(h))
    for i,j in B:
        u,v=lab[i],lab[j]
        if u==v:return False
        lab=[v if r==u else r for r in lab]
    return True
def connected(h,E):
    seen={0}
    for _ in range(h):
        for e in E:
            if any(i in seen for i in e):seen.update(e)
    return len(seen)==h

@cache
def maps(sig):
    groups=[tuple(i for i,v in enumerate(sig) if v==t)for t in sorted(set(sig))]
    need(sum(groups,())==tuple(range(len(sig))),'sorted signature')
    return [sum(m,()) for m in product(*(permutations(z) for z in groups))]

def rep(h,E,B,L):
    # Direct edges, subdivided edges, and the set of centers with a petal.
    sig=tuple((int(i in L),sum(i in t for t in B),sum(i in t for t in E))for i in range(h))
    if tuple(sorted(sig))!=sig:return
    if min(2*w+b+e for w,b,e in sig)<3 or not connected(h,E+B):return
    group=[]
    for p in maps(sig):
        F=tuple(edge(p[i],p[j])for i,j in E)
        C=tuple(edge(p[i],p[j])for i,j in B)
        key=tuple(sorted(F)),tuple(sorted(C))
        if key<(E,B):return
        if key==(E,B):
            perm=tuple(E.index(e) for e in F)+tuple(len(E)+B.index(b)for b in C)+tuple(len(E)+len(B)+L.index(p[i])for i in L)
            group.append((p,perm))
    return group

def graphs(D):
    for h in range(4,D//2+1):
        pairs=tuple(combinations(range(h),2))
        for k in range(h+1-h%2,D-h+1,2):
            if k%2!=1:raise ValueError('parity')
            m=(k+D)//2
            for l in range(min(h,(k-h)//2)+1):
                b=k-h-2*l
                a=m-2*b-3*l
                if b>=h or a<2 or a>len(pairs):continue
                L=tuple(range(h-l,h))
                for B in combinations(pairs,b):
                    if not forest(h,B):continue
                    sig=tuple((int(i in L),sum(i in e for e in B))for i in range(h))
                    if sig!=tuple(sorted(sig)):continue
                    for E in combinations(pairs,a):
                        g=rep(h,E,B,L)
                        if g:yield h,k,m,E,B,L,g

def flip(i):return (3-i)%3
def canonical(t,group):
    for _,p in group:
        v=tuple(t[j]for j in p)
        if v<t or tuple(map(flip,v))<t:return False
    return True

def has_square(n,E,t):
    for c in (1,2):
        nbr=[set()for _ in range(n)]
        for (u,v),s in zip(E,t):
            if s==c:nbr[u].add(v);nbr[v].add(u)
        if any(len(u&v)>=2 for u,v in combinations(nbr,2)):return True
    return False

def tables(h,E,B,L,t):
    a=len(E);b=len(B)
    real=E+tuple((v,h+j)for j,x in enumerate(B)for v in x)
    mark=t[:a]+tuple(c for c in t[a:a+b]for _ in range(2))
    W=dict(zip(L,t[a+b:]));flags=[];hood=[];tabs=[];same=0
    if has_square(h+b,real,mark):return
    labels=list(mark)
    for i in range(h):
        F,A,C=(tuple(j for j,e in enumerate(real)if i in e and mark[j]==col)for col in range(3))
        r,s=bool(A),bool(C)
        w=W.get(i,0);index=None
        if w:
            hit=(w==1 and r)or(w==2 and s)
            same+=hit
            index=len(labels)
            labels.append(w+2+2*int(hit))
            r|=w==1;s|=w==2
        if len(F)>4:raise ValueError('free arity')
        valid=choices(len(F),r,s)
        if not valid:return
        flags.append(r and s)
        hood.append((F,A,C,w,index));tabs.append(valid)
    if same>1 or max(len(z[0]) for z in hood)<2:return
    for j,(u,v) in enumerate(E):
        if t[j] and flags[u] and flags[v]:return
    return tuple(labels),hood,tabs

def stabilizer(h,t,hood,tabs,group):
    for p,perm in group:
        for inv in (0,1):
            if any(t[perm[j]]!=(flip(c) if inv else c)for j,c in enumerate(t)):continue
            if not inv and tuple(range(h))==p:continue
            a=[None]*h
            for i,u in enumerate(p):
                F,G=hood[i][0],hood[u][0]
                res={}
                for val in tabs[i]:
                    out=0
                    for z in range(1<<len(G)):
                        x=sum((((z>>G.index(perm[l]))&1)^inv)<<k for k,l in enumerate(F))
                        out|=(((val>>x)&1)^inv)<<z
                    need(out in tabs[u],"action")
                    res[val]=out
                a[u]=(i,res)
            yield a
@cache
def bitmask(d):
    n=1<<d
    return tuple(((1<<n)-1)//((1<<(1<<j))+1)<<(1<<j)for j in range(d))
@cache
def local(d,hood,choices_i):
    F,A,C,w,idx=hood
    one=(1<<(1<<d))-1;bit=bitmask(d)
    yes=one;no=one
    for j in A:yes&=bit[j]
    for j in C:no&=one^bit[j]
    ap=bit[idx]if w==2 else 0
    bn=one^bit[idx]if w==1 else 0
    minterms=[one]
    for f in F:minterms=[x&(one^bit[f])for x in minterms]+[x&bit[f]for x in minterms]
    out={}
    for g in choices_i:
        f=sum(y for j,y in enumerate(minterms) if (g>>j)&1)
        out[g]=((one^no)|f|ap,(one^yes)|(one^f)|bn)
    return out
def configurations(h,E,B,L,t,labels,hood,tabs,group):
    d=len(labels);a=len(E);b=len(B)
    H=T=(1<<(1<<d))-1;one=H
    bit=bitmask(d)
    for j,c in enumerate(labels):
        if c==1:H&=bit[j]
        if c==2:T&=one^bit[j]
    for j in range(b):
        u,v=bit[a+2*j],bit[a+2*j+1]
        if t[a+j]==1:T&=one^(u&v)
        else:H&=u|v
    st=tuple(stabilizer(h,t,hood,tabs,group))
    loc=[local(d,z,gs)for z,gs in zip(hood,tabs)]
    for f in product(*tabs):
        if not canonf(f,st):continue
        yh,yt=H,T
        for i,g in enumerate(f):
            y,z=loc[i][g]
            yh&=y;yt&=z
        need(not yh&yt,"overlap")
        for j in range(d):
            shift=1<<j
            need(not (((yh&~bit[j])<<shift)&~yh) and not (((yt&bit[j])>>shift)&~yt),"monotonicity")
        yield f,yh,yt
def bits(d,h,t):
    y=bytearray(b'0'*(1<<d))
    for v,c in ((h,49),(t,50)):
        while v:
            y[(v&-v).bit_length()-1]=c;v&=v-1
    return y.decode()
def digits(vals):return ''.join(map(str,vals)) or '-'
def rows(D,skip,stop):
    for r,(h,k,m,E,B,L,g) in enumerate(graphs(D)):
        if k<skip or k>stop:continue
        for c,t in enumerate(product(*([(0,1,2)]*len(E)+[(1,2)]*(len(B)+len(L))))):
            if not canonical(t,g):continue
            spec=tables(h,E,B,L,t)
            if not spec:continue
            labels,hood,tabs=spec;d=len(labels)
            need(d==m-2*len(L),"size mismatch")
            for f,y,z in configurations(h,E,B,L,t,labels,hood,tabs,g):
                name='/'.join([str(h),digits(i for e in E for i in e),digits(i for e in B for i in e),digits(L),digits(t),'.'.join(map(str,f))])
                yield r,h,k,m,len(B),len(L),name,d,labels,y,z

if __name__=='__main__':
    D=int(sys.argv[1])
    lo=int(sys.argv[2])if len(sys.argv)>2 else 5
    hi=int(sys.argv[3])if len(sys.argv)>3 else 99
    need(D>=9 and D%2==1,"D")
    count=Counter()
    for i,(r,h,k,m,b,l,name,d,labels,y,z) in enumerate(rows(D,lo,hi)):
        count[h,k,m,b,l,d]+=1
        print(i,name,k-2*l,d,digits(labels),bits(d,y,z))
    print("D",D,"k",lo,hi,"profiles",sum(count.values()),"by(h,k,m,b,l,d)",sorted(count.items()),file=sys.stderr)
