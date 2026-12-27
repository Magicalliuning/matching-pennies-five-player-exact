from scan import E,autos
G=tuple(autos(E))
def bias_shapes():
    for x in range(1024):
        def permute(p):
            return sum(((x>>p[i])&1)<<i for i in range(10))
        if all(x<=permute(p)<=1023-x for p in G):
            yield x
if __name__=='__main__':
    for x in bias_shapes():
        print(x,0,0)
