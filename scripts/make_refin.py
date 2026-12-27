#!/usr/bin/env python3
"""Prefix hole records with the group description. No reordering."""
import sys
def need(t,msg):
    if not t: raise ValueError(msg)
def main(desc,holes):
    types={}
    with open(desc) as f:
        for line in f:
            z=list(map(int,line.split()))
            j,nb=z[:2]
            need(len(z)==92+nb and j not in types,'description')
            types[j]=(z[2:92],set(z[92:]))
    last=-1
    with open(holes) as f:
        for line in f:
            z=list(map(int,line.split()))
            need(len(z)==23,'record')
            j,b=divmod(z[0],1024)
            data,bs=types[j]
            need(b in bs,'shape')
            if j!=last:
                print(-j-1,*data);last=j
            print(*z)
if __name__=='__main__':main(*sys.argv[1:])
