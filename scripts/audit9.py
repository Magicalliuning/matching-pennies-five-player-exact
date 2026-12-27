#!/usr/bin/env python3
"""Compare regenerated nine-edge representatives and closed logs."""
import sys
from orbits import generate_reps,line
from pathlib import Path
from itertools import zip_longest
def need(ok,s):
    if not ok:raise ValueError(s)
def check(rep,truth,log):
    j,num,t,f,H,T=rep
    key=9000000+j
    need(truth==line(key,9,H,T),'input truth table')
    s=log.split()
    need(len(s)==13 and s[0]==str(key) and s[1]=='closed','record mismatch')
    nodes,d,fail,*why=map(int,s[2:])
    need(0<d<=48 and not fail and 0<nodes<=5000000 and min(why)>=0,'record bounds')
    need(2*sum(why)==nodes+1,'binary tree')
    need(not why[3],'unassigned cut')
    return nodes,d
def logs(z):
    with open(z)as h:
        for line0 in h:
            yield line0.rstrip('\n')
def main():
    base=Path(__file__).resolve().parent
    num_cases=total=depth=0
    groups=set()
    for j,(r,truth,log) in enumerate(zip_longest(generate_reps(9),logs(base/'s9.txt'),logs(base/'station9.log'))):
        need(None not in (r,truth,log),'length mismatch')
        num,t,f,H,T=r
        data=j,num,t,f,H,T
        nodes,d=check(data,truth,log)
        total+=nodes
        depth=max(depth,d)
        groups.add(num);num_cases+=1
        if j==0:
            for val in [log.replace('closed','open'),' '.join(log.split()[:1]+['closed','1','1','1']+['0']*8),log+' 9',
                         log.replace('9000000','0'),log.replace(str(nodes),'2'),log.replace('closed','failed')]:
                try:
                    check(data,truth,val)
                except ValueError:pass
                else:raise RuntimeError('accepted an altered record')
    need(num_cases==28443 and len(groups)==177,'orbit count')
    print('groups',len(groups),'profiles',num_cases,'nodes',total,'max depth',depth,'record mutations rejected',6)
if __name__=='__main__':main()
