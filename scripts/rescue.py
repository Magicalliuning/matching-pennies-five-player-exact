#!/usr/bin/env python3
"""Rerun each unsuccessful row of a depth-26 transcript separately."""
from itertools import zip_longest
from pathlib import Path
import sys
def need(ok,msg):
    if not ok:raise ValueError(msg)
def main(name,mode):
    need(mode in ['split','join'],'mode')
    bad=[];shifts=[]
    if mode=='join':
        linked=open(name+'.linked','w')
        fixed=iter(open(name+'.retry'))
    else:
        holes=open(name+'.fixholes','w')
    with open(name+'.deep') as logs,open(name+'.holes') as inputs:
        for j,(line,point) in enumerate(zip_longest(logs,inputs)):
            need(line and point and line.endswith('\n') and point.endswith('\n'),'short')
            row=line.split()
            need(len(row)==14 and row[:2]==[str(j),point.split()[0]],'ordinal or key')
            if row[2]=='open' or int(row[3])>=100000:
                i=len(bad);bad.append(j)
                if mode=='split':holes.write(point)
                else:
                    retry=next(fixed,None)
                    need(retry and retry.endswith('\n'),'missing retry')
                    out=retry.split()
                    need(len(out)==14 and out[:3]==[str(i),row[1],'closed'],'bad retry')
                    line=str(j)+' '+retry.split(' ',1)[1]
            else:need(row[2]=='closed','unknown result')
            if mode=='join':linked.write(line)
    ids=''.join(str(x)+'\n'for x in bad)
    if mode=='split':
        holes.close()
        Path(name+'.indices').write_text(ids)
    else:
        linked.close()
        need(next(fixed,None) is None,'excess retry')
        need(Path(name+'.indices').read_text()==ids,'bad mapping')
    print(mode,'needed',len(bad),'rechecks of',j+1,'rows')
if __name__=='__main__':main(*sys.argv[1:])
