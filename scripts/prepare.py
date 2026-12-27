from profiles import *
def encode(e,c,fs,H,T,r,idx):
    n=len(e)
    signs=''.join('1' if x in H else '2' if x in T else '0' for x in range(1<<n))
    return f'{r*10000+idx} {n} {signs}'
def select(rs):
    for r in rs:
        e=decode(graphs[r])
        for idx,(c,f,H,T) in enumerate(rows(e)):
            if set(c)=={'A'}:continue
            yield encode(e,c,f,H,T,r,idx)
if __name__=='__main__':
    import sys
    for line in select(map(int,sys.argv[1:])):
        print(line)
