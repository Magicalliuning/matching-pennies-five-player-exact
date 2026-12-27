#!/usr/bin/env python3
"""Cross-link the integer K5 logs. Recomputing the inequalities is separate."""
import sys
from itertools import zip_longest
from audit10 import need, ints, rows, shallow, deep, generate_types, batch
def read_groups():
    d={i:r for i,t,r in generate_types()}
    need(list(d.values())==list(ints("allgroups.txt")),"types")
    need(len(d)==30 and sum(z[1] for z in d.values())==8274,"sizes")
    return d
def partial(d,fn,depth=30,deep_limit=100000,stage1=False):
    desc=list(ints(fn+".txt"))
    need(desc and all(d.get(z[0])==z and z[0] for z in desc),"types in "+fn)
    targets=[z[0]*1024+b for z in desc for b in z[92:]]
    nkeys=len(targets)
    need(nkeys==len(set(targets)),"repeated roots")
    holes=ints(fn+".holes")
    deep_log=None if stage1 else rows(fn+(".linked" if fn=="origp" else ".deep"))
    n=sent=dn=mh=ma=0; md=depth
    for row,expected in zip_longest(rows(fn+".log"),targets):
        need(row and expected is not None,"log size")
        g,b,r,p,part,u,s,v,h,lev=map(int,row.split())
        need(1024*g+b==expected and 0<=b<1024,"wrong root")
        m=sum(d[g][2:92:18])
        need(0<r<30000000 and min(p,part,u,s,v,h,lev)>=0 and part<=p,"counts")
        need(r==2*(u+s)+1==2*(p+v+h)-1,"shallow tree")
        need(lev<=depth-10+m,"shallow depth")
        ma=max(ma,lev); n+=r
        for _ in range(h):
            z=next(holes,None)
            need(z is not None and len(z)==23 and z[0]==expected,"hole")
            hn,tn=z[1:3]; l,k=z[3::2],z[4::2]
            need(0<=hn<1<<m and 0<=tn<1<<m and not (hn&tn),"assignment")
            need(min(k)>=1 and sum(k)==depth and all(0<=x<1<<y for x,y in zip(l,k)),"dyadic")
            need(sum((x>>(y-1))<<j for j,(x,y) in enumerate(zip(l,k)))==b,"root containment")
            if not stage1:
                line=next(deep_log,None)
                need(line is not None,"missing deep log")
                rr=line.split()
                need(len(rr)==14 and rr[:3]==[str(sent),str(expected),"closed"],"open or wrong key")
                t,e,f,o,h1,h2,*causes=map(int,rr[3:])
                need(o==0 and min(e,f,*causes)>=0 and 0<t<(1000000 if fn=="origp" else deep_limit),"deep budget")
                need(t==2*(e+f)+1==2*sum(causes)-1,"deep tree")
                need(depth<=h1<=48 and h1-depth<=h2<=48-depth+m-(hn|tn).bit_count(),"deep depth")
                md=max(md,h1);mh=max(mh,h2);dn+=t
            sent+=1
    need(next(holes,None) is None,"extra hole")
    if not stage1:need(next(deep_log,None) is None,"extra deep row")
    else:need(sent>0,"no need to separate")
    print(fn,"types",*[z[0]for z in desc],"boxes",nkeys,"shallow",n,"depth",ma,
          "transfers",sent,"deep",("pending" if stage1 else dn),"max bias",("pending"if stage1 else md),"extra depth",("pending" if stage1 else mh))
    return {r[0] for r in desc},n+dn,nkeys
def main(names):
    d=read_groups()
    complete=names[0]=="--complete"
    stage1=names[0]=="--shallow"
    if complete or stage1:names=names[1:]
    tags=set();count=total=0
    for name in names:
        dep=26 if (name=="origp" or name.startswith("v26")) else 30
        groups,nn,nk=partial(d,name,dep,stage1=stage1)
        need(not groups&tags,"duplicate type")
        tags|=groups; count+=nk; total+=nn
    print("forced types",len(tags),"roots",count,"nodes",total)
    if complete:
        need(tags==set(d)-{0} and count==8256,"uncovered forced boxes")
        from audit10 import main as free_replay
        sys.argv=sys.argv[:1]
        free_replay()
        free=sum(int(line.split()[2]) for name in ("tiny","free4","q28","last8") for line in rows(name+".log"))
        free+=sum(int(line.split()[3]) for name in ("free4","q28","last8") for line in rows(name+".deep"))
        need(free==99735260,"free totals")
        total+=free
        print("K5 all 30 types, 8274 half-boxes, nodes",total)
if __name__=="__main__":main(sys.argv[1:])
