#!/usr/bin/env python3
"""Integrity checks for exact stationary-box jobs. Rebuild the C run to audit the actual cuts."""
from pathlib import Path
from sys import argv
from prepare import select
def require(ok,name):
    if not ok:raise ValueError(name)

def check(ins,outs,which):
    if which==7:
        want=(5,6);counts={5:7,6:11}
    elif which==8:
        want=(7,8);counts={7:187,8:534}
    else:
        raise ValueError('unsupported edge count')
    require(len(ins)==len(outs)==sum(counts.values()),'coverage')
    hist={r:0 for r in want}
    total=0
    depth=0
    for il,ol in zip(ins,outs):
        p=il.split()
        require(len(p)==3,'input fields')
        j,n,S=p
        g=int(j)//10000
        require(g in hist and int(n)==which,'graph')
        hist[g]+=1
        require(len(S)==1<<which and set(S)==set('012'),'truth table')
        for m,c in enumerate(S):
            for i in range(which):
                if c=='1': require(S[m|1<<i]=='1','upper set')
                if c=='2': require(S[m&~(1<<i)]=='2','lower set')
        q=ol.split()
        require(len(q)==13 and ol==' '.join(q),'log fields')
        require(q[0]==j and q[1]=='closed' and q[2::2][:3]==['nodes','depth','fail'],'log ID')
        require(q[7]=='0' and q[8]=='hit','failure')
        sz,h=int(q[3]),int(q[5])
        dims=list(map(int,q[9:]))
        require(0<h<=48 and min(dims)>=0 and 2*sum(dims)==sz+1,'tree count')
        total+=sz
        depth=max(h,depth)
    require(hist==counts,'shape counts')
    return total,depth,hist

if __name__=='__main__':
    which=int(argv[1]) if len(argv)>1 else 8
    z=Path(__file__).resolve().parent
    ins=(z/('s%d.txt'%which)).read_text().splitlines()
    outs=(z/('station%d.log'%(which-6))).read_text().splitlines()
    out=check(ins,outs,which)
    require(ins==list(select((5,6) if which==7 else (7,8))),'regenerate inputs')
    print('edges',which,'nodes, depth, counts',out)
    for key,action in [('truncated',lambda a,b:a.pop()),
        ('false status',lambda a,b:b.__setitem__(0,b[0].replace('closed','open'))),
        ('bad tree',lambda a,b:b.__setitem__(0,b[0].rsplit(' ',1)[0]+' 100000000')),
        ('bad truth',lambda a,b:a.__setitem__(0,a[0][:-1]+'?')),
        ('reordered',lambda a,b:b.reverse()),
        ('negative control',lambda a,b:b.__setitem__(0,b[0].replace('fail 0','fail 1')))]:
        i,o=ins[:],outs[:]
        action(i,o)
        try:
            check(i,o,which)
        except ValueError as exc:print('rejected',key,str(exc))
        else:raise RuntimeError('mutation accepted')
