#!/usr/bin/env python3
"""Check the record identities, complete binary trees and explicitly closed leaves."""
import sys
from itertools import zip_longest
from collections import Counter

def need(s,msg):
    if not s:raise ValueError(msg)
def validate(tag,cap,budget):
    rows=nodes=depth=0
    hist=Counter()
    with open(tag+'.in') as data,open(tag+'.v2')as log:
        for i,(a,b) in enumerate(zip_longest(data,log)):
            need(a and b and a.endswith('\n') and b.endswith('\n'),'length')
            x,y=a.split(),b.split()
            need(len(x)==6 and len(y)==16 and x[:5]==y[:5] and x[0]==str(i),'input')
            n=int(x[2]);d=int(x[3]);types=x[4]
            need(n in (5,7,9) and len(x[-1])==1<<d and len(types)==d,'dimensions')
            need(y[5]=='closed','not closed')
            count,h,fail,*why=map(int,y[6:])
            need(0<count<budget and 0<=h<=cap and not fail and min(why)>=0,'limits')
            need(count==2*sum(why)-1,'tree')
            k=n+2*sum(c>'2'for c in types)
            m=d+k-n
            need(2*m-k==13,'D')
            hist[int(x[1][0]),k,m]+=1
            rows+=1;nodes+=count;depth=max(depth,h)
    need(rows>0,"empty")
    print(tag,"total",rows,"nodes",nodes,"max-depth",depth,"distribution",sorted(hist.items()))
if __name__=='__main__':
    validate(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
