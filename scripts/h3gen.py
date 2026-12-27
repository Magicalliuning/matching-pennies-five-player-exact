#!/usr/bin/env python3
"""All possible mixed three-hub cores with two single degree-two players."""
from itertools import product
from collections import Counter
import sys
edges=((0,1),(1,2),(0,2))
def reflected(r):
    a,b,w0,w1,w2,m,g0,g1,g2=r
    return (b,a,w2,w1,w0,(m&4)|((m&1)<<1)|((m&2)>>1),g2,g1,g0)
def dual(r):
    a,b,w0,w1,w2,m,g0,g1,g2=r
    def flip(x):return 3-x if x else 0
    return (flip(a),flip(b),flip(w0),flip(w1),flip(w2),m,flip(g0),flip(g1),flip(g2))
def valid(r):
    a,b,w0,w1,w2,m,*g=r;W=(w0,w1,w2)
    if min(r,reflected(r),dual(r),dual(reflected(r)))!=r:return False
    same=0;hi=[False]*3;lo=[False]*3
    for i,bridge in enumerate(((a,),(a,b),(b,))):
        deg=sum((m>>j)&1 for j,e in enumerate(edges) if i in e)
        if deg+len(bridge)+2*bool(W[i])<3:return False
        same+=W[i] in bridge
        colours=set(bridge)|{W[i]}
        if deg==1:
            if g[i] or not (1 in colours and 2 in colours):return False
        elif deg==2:
            if not g[i] or g[i] not in colours:return False
        else:return False
        # g=1 is OR, g=2 is AND, g=0 is a copy.
        hi[i]=W[i]==1 and g[i]!=1
        lo[i]=W[i]==2 and g[i]!=2
    if same>1:return False
    # An A petal needs Pr(g_i)>lambda, a B petal Pr(g_i)<lambda.
    for j,(i,k) in enumerate(edges):
        if m>>j&1 and ((hi[i] and lo[k])or(lo[i] and hi[k])):return False
    return True
def describe(r):
    a,b,w0,w1,w2,m,*g=r;W=(w0,w1,w2)
    free=[e for j,e in enumerate(edges)if m>>j&1]
    symbols=[1 if a==1 else 2]*2+[1 if b==1 else 2]*2+[0]*len(free)
    wings={}
    for i,t in enumerate(W):
        if t:
            wings[i]=len(symbols)
            bridge=((a,),(a,b),(b,))[i]
            # 3: A petal; 4: B petal; add 2 to mark a same-colour bridge.
            symbols.append(2+t+2*(t in bridge))
    d=len(symbols)
    if not 6<=d<=10:raise ValueError('dimension')
    out=[]
    for z in range(1<<d):
        bit=lambda e:(z>>e)&1
        h=t=True
        for j,R in enumerate((a,b)):
            u,v=bit(2*j),bit(2*j+1)
            if R==1:h&=u&v;t&=not(u&v)
            else:h&=u|v;t&=not(u|v)
        for i,inc in enumerate(((0,),(1,2),(3,))):
            A=any(symbols[e]==1 and not bit(e) for e in inc)
            B=any(symbols[e]==2 and bit(e) for e in inc)
            bits=[bit(4+j)for j,e in enumerate(free)if i in e]
            local=all(bits) if g[i]==2 else any(bits)
            h&=B or local or (W[i]==2 and bit(wings[i]))
            t&=A or (not local) or (W[i]==1 and not bit(wings[i]))
        out.append(1 if h else 2 if t else 0)
        if h and t:raise ValueError('both')
    for j in range(d):
        for z in range(1<<d):
            u=out[z];v=out[z|(1<<j)]
            if (u==1 and v!=1) or (v==2 and u!=2): raise ValueError('monotonicity')
    return d,''.join(map(str,symbols)),''.join(map(str,out))
def rows():
    for r in product((1,2),(1,2),range(3),range(3),range(3),(3,5,6,7),range(3),range(3),range(3)):
        if valid(r):yield r
if __name__=='__main__':
    stat=Counter()
    for j,r in enumerate(rows()):
        d,sy,val=describe(r)
        stat[(d,sum(x!=0 for x in r[2:5]))]+=1
        print(j,''.join(map(str,r)),d,sy,val)
    print('families',sum(stat.values()),'dimensions/wings',sorted(stat.items()),file=sys.stderr)
