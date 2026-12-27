from orbits import stabilizer,generate_reps
from scan import generate,decode,graphs,E,autos
from itertools import permutations
def has_square(t):
    edges=dict(zip(E,t))
    def col(i,j):
        return edges[tuple(sorted((i,j)))]
    for i,j,k,l in permutations(range(5),4):
        if min(i,j,k,l)!=i or j>=l:continue
        if col(i,j) and col(i,j)==col(j,k)==col(k,l)==col(l,i):return True
    return False
def cycnum(g,tab):
    cnt=1
    used=set()
    for i in range(5):
        if i in used:continue
        now=i;perm={v:v for v in tab[i]}
        while True:
            used.add(now)
            j,d=g[now]
            perm={v:perm[d[v]] for v in d}
            now=j
            if now==i:break
        cnt*=sum(perm[v]==v for v in perm)
    return cnt
def report():
    total=nonsq=0
    for j,(t,h,tab) in enumerate(generate(E)):
        s=list(stabilizer(E,t,h,tab))
        count=1
        for a in tab:count*=len(a)
        r,a=divmod(count+sum(cycnum(g,tab) for g in s),1+len(s))
        if a:raise ValueError("nonintegral")
        nm=''.join('.AB'[z]for z in t)
        print(j,nm,len(s)+1,count,r,int(has_square(t)),','.join(str(len(z))for z in tab))
        total+=r
        if not has_square(t):nonsq+=r
    print("all",total,"no square",nonsq)
if __name__=='__main__':report()
