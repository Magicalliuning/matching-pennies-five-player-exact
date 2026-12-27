#!/usr/bin/env python3
"""Structural verification of coverage and the linked two-stage proof logs.
This does not replace recomputing the corner inequalities in C."""
import sys
from pathlib import Path
from itertools import zip_longest
from collections import Counter
from families10 import generate_types
def need(ok,msg):
    if not ok:raise ValueError(msg)
def rows(file):
    with open(file) as f:
        for line in f:
            need(line.endswith('\n'),'truncated row')
            yield line[:-1]
def ints(file):
    for line in rows(file):
        yield list(map(int,line.split()))
def shallow(line,forced,budget):
    if forced:
        tag,base,n,pr,part,bias,tie,invalid,hole,d=map(int,line.split())
    else:
        s=line.split()
        need(s[1::2]==['nodes','pruned','partial','bias','tie','invalid','deep','md'],'shallow labels')
        base,n,pr,part,bias,tie,invalid,hole,d=map(int,s[::2])
        tag=0
    need(0<=tag<119 and 0<=base<1024,'key')
    need(0<n<budget and 0<=d<=46 and min(pr,part,bias,tie,invalid,hole)>=0 and part<=pr,'shallow values')
    need(n==2*(bias+tie)+1==2*(pr+hole+invalid)-1,'incomplete shallow tree')
    return tag*1024+base,n,hole,d
def deep(line,j,key,limit):
    r=line.split()
    need(len(r)==14 and r[0]==str(j) and r[1]==str(key) and r[2]=='closed','deep key')
    n,a,b,fail,d,l,*reason=map(int,r[3:])
    need(not fail and 0<n<limit and 26<=d<=48 and 0<=l<=52 and l>=d-26 and min(a,b,*reason)>=0,'deep bounds')
    need(n==2*(a+b)+1==2*sum(reason)-1,'incomplete deep tree')
    return n,d
def validate_hole(raw,keys,desc):
    need(len(raw)==23,'hole size')
    key,h,t=raw[:3]
    need(key in keys and keys[key]>0,'hole key')
    g,base=divmod(key,1024)
    l,k=raw[3::2],raw[4::2]
    unknown=sum(desc[g][2:92:18])
    need(0<=h<1<<unknown and 0<=t<1<<unknown and not h&t,'decision masks')
    need(sum(k)==26 and min(k)>=1 and all(0<=a<1<<b for a,b in zip(l,k)),'cell')
    need(base==sum((a>>(b-1))<<i for i,(a,b) in enumerate(zip(l,k))),'cell sign')
    return key
def batch(desc,name,expected,forced,budget,deep_budget,holes=True):
    keys=Counter()
    total=dtot=nd=0
    md=26;md_shallow=0
    sfile=name+'.log'
    for row,e in zip_longest(rows(sfile),expected):
        need(None not in (row,e),'shallow length')
        key,n,h,d=shallow(row,forced,budget)
        need(key==e and key not in keys,'order or duplicate')
        keys[key]=h;total+=n;md_shallow=max(md_shallow,d)
    if holes:
        for j,(r,l) in enumerate(zip_longest(ints(name+'.holes'),rows(name+'.deep'))):
            need(None not in (r,l),'deep length')
            k=validate_hole(r,keys,desc);keys[k]-=1
            n,d=deep(l,j,k,deep_budget)
            dtot+=n;md=max(md,d);nd+=1
    need(sum(keys.values())==0,'unexamined holes')
    print(name,'boxes',len(keys),'shallow',total,'shallow depth',md_shallow,'transfers',nd,'deep',dtot,'bias depth <=',md)
    return total+dtot
def tamper(desc):
    bad=0
    def rejected(f,*args):
        nonlocal bad
        try: f(*args)
        except ValueError:bad+=1
        else: raise RuntimeError('mutation accepted')
    l=next(rows('tiny.log'))
    for r in (l.replace('nodes','nodesX'),l.replace('910275','910274'),l+' 0',l.replace('deep 0','deep 1')):
        rejected(shallow,r,False,5000000)
    x=next(rows('free4.deep'))
    for r in (x.replace('closed','open'),x.replace('26','25'),x+' 0',x.replace('closed 1','closed 3')):
        rejected(deep,r,0,20,100000)
    y=next(ints('free4.holes'))
    for i,z in [(0,21),(1,1<<30),(2,y[1]),(3,-1),(4,0)]:
        w=list(y);w[i]=z
        rejected(validate_hole,w,{20:1},desc)
    print('structure mutations rejected',bad)
def main():
    expected={i:row for i,t,row in generate_types()}
    got=list(ints('allgroups.txt'))
    need(got==list(expected.values()),'encoding')
    need(len(expected)==30 and sum(r[1] for r in got)==8274,'box count')
    masks=expected[0][92:]
    need(list(ints('trivial.txt'))==[expected[0]],'free group')
    blocks=[('tiny','small',5,5000000),('free4','free4',4,50000000),('q28','q28',1,20000000),('last8','last8',8,30000000)]
    pos=total=0
    for log,raw,length,limit in blocks:
        keys=masks[pos:pos+length]
        need(list(ints(raw+'.txt'))==[[b,0,0] for b in keys],'free inputs')
        total+=batch(expected,log,keys,False,limit,100000,log!='tiny')
        pos+=length
    need(pos==len(masks)==18,'free shapes')
    print('all-free nodes',total)
    tamper(expected)
    if len(sys.argv)>1:
        groups=[]
        for pred in sys.argv[1:]:
            r=list(ints(pred+'.txt'))
            for row in r:
                need(row==expected[row[0]],'descriptor')
                groups.append(row[0])
            keys=[row[0]*1024+b for row in r for b in row[92:]]
            total+=batch(expected,pred,keys,True,30000000,100000)
        need(sorted(groups)==list(expected)[1:],'forced coverage')
        print('all K5 nodes',total)
if __name__=='__main__':main()
