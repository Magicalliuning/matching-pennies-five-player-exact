from scan import *
def events(e,types,hood,f):
    H=[];T=[]
    for k in range(1<<len(e)):
        h=t=True
        for i,(F,R,S) in enumerate(hood):
            A=all(k>>r&1 for r in R)
            B=any(k>>s&1 for s in S)
            g=f[i]>>sum(((k>>j)&1)<<l for l,j in enumerate(F))&1
            h=h and A and (B or g)
            t=t and not B and (not A or not g)
        if h:H.append(k)
        if t:T.append(k)
    return H,T
def minimal(H):
    return [i for i in H if all(i^(1<<k) not in H for k in range(i.bit_length()) if i>>k&1)]
def pretty(a,n):
    return ' '.join(''.join(chr(97+j)for j in range(n)if x>>j&1) for x in a)
def rows(e):
    for t,hood,fs in generate(e):
        tag=''.join('.AB'[z]for z in t)
        for f in product(*fs):
            H,T=events(e,t,hood,f)
            yield tag,f,H,T
if __name__=='__main__':
    for r in (5,6):
        e=decode(graphs[r])
        print(e)
        for idx,(tag,f,H,T) in enumerate(rows(e)):
            print(idx,tag,f,len(H),len(T),pretty(minimal(H),len(e)),'vs',pretty(minimal([(1<<len(e))-1-x for x in T]),len(e)))
