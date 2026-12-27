#!/usr/bin/env python3
"""Recompile all nine-edge menus, validate the half-box partition and the integer records."""
import sys
from itertools import zip_longest
from groupgen9 import generate
from sparsegen import need

def audit(infile,logfile,limit=5000000):
    gno=roots=nodes=total=depth=mx=tie=0
    with open(infile)as inp,open(logfile)as log:
        for j,c,t,shapes,menu in generate('density13k5.in'):
            row=next(inp,None)
            need(row and row.split()==list(map(str,[j,c,t,len(shapes),*menu,*shapes])),'input')
            need(len(shapes)==len(set(shapes))and j==gno,'order')
            gno+=1;total+=c
            for x in shapes:
                s=next(log,None)
                need(s and s.endswith('\n'),'incomplete log')
                f=s.split()
                need(len(f)==18 and f[:5]==[str(j),t,str(c),str(x),'closed'],'open or order')
                n,d,u,e,p,q,*why=map(int,f[5:])
                need(min(e,p,q,*why)>=0 and u==0 and 9<=d<=45 and 0<n<limit,'limits')
                need(n==2*(e+sum(why))-1 and n>=2*(p+q)+1,'tree')
                roots+=1;nodes+=n;depth=max(depth,d);mx=max(mx,n);tie+=q
        need(next(inp,None)is None and next(log,None)is None,'unread lines')
    need(gno==62 and total==26657,'total')
    print('families',gno,'table orbits',total,'roots',roots,'nodes',nodes,'depth',depth,
          'max per root',mx,'partial table splits',tie,'open',0)
if __name__=='__main__':audit(*sys.argv[1:])
