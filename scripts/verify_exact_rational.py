#!/usr/bin/env python3
"""Read rational intervals as integer data. No reliance on generator, solver or floats."""
from fractions import Fraction as Q
from pathlib import Path
from copy import deepcopy
import sys, json

def require(test, label):
    if not test:
        raise ValueError(label)

def exact_keys(obj, names):
    require(type(obj) is dict and set(obj)==set(names.split()), 'wrong fields')

def integer(v):
    require(type(v) is int, 'integer expected')
    return v

def read_q(pair):
    require(type(pair) is list and len(pair)==2, 'rational pair')
    a,b = map(integer, pair)
    require(b>0, 'denominator')
    q=Q(a,b)
    require(q.numerator==a and q.denominator==b, 'unreduced fraction')
    return q

def check(data, verbose=False):
    exact_keys(data,'schema rows')
    require(data['schema']=='odd-benchmark/1','schema')
    rows=data['rows']
    ms=(1,2,3,4,8,16,32)
    require(type(rows) is list and len(rows)==len(ms),'row count')
    for m,r in zip(ms,rows):
        names='m denominator x_lower x_upper value_scale lower_units upper_units'
        exact_keys(r,names+(' one_pair' if m==1 else ''))
        k,d,i,j,c,l,h=[integer(r[s]) for s in names.split()]
        require(k==m and d==10**27 and c==10**23,'index or scale')
        require(0<i<j<d and j==i+1,'x bracket')
        x,y=Q(i,d),Q(j,d)
        A=lambda z: z**3
        B=lambda z: 3*(1-z)**2-2*(1-z)**3
        P=lambda z: 2*z*z/(1+z)
        H=lambda z: A(z)*P(z)**m
        T=lambda z: B(z)*(1-P(z))**m
        require(H(x)<T(x) and T(y)<H(y),'root not enclosed')
        require(0<l<h<c and h-l==1,'width')
        require(Q(l,c)<=H(x) and H(y)<=Q(h,c),'value not enclosed')
        if m==1:
            u=r['one_pair']
            exact_keys(u,'team_p devil_heads payoff')
            p,t,v=map(read_q,[u['team_p'],u['devil_heads'],u['payoff']])
            require(0<p<1 and 0<t<1,'LP feasibility')
            require(A(x)*p==B(x)*(1-p)==v,'primal')
            require(A(x)*t==B(x)*(1-t)==v,'dual')
            require(Q(l,c)<v<Q(h,c),'LP value')
            require(v>Q(295285625712,2123189453125),'not above stated example')
        if verbose:
            print('n=%d   %d / %d < V_group < %d / %d'%(2*m+3,l,c,h,c))

def reject_number(s):
    raise ValueError('noninteger literal')

def no_duplicate(items):
    require(len(dict(items))==len(items),'duplicate key')
    return dict(items)

def negative_tests(data):
    edits=[('index',['rows',1,'m'],1),
           ('root',['rows',0,'x_lower'],-1),
           ('endpoint',['rows',0,'upper_units'],-1),
           ('primal',['rows',0,'one_pair','team_p',0],1),
           ('dual',['rows',0,'one_pair','devil_heads',0],1),
           ('payoff',['rows',0,'one_pair','payoff',0],1),
           ('negative-control',['rows',0,'lower_units'],10**21)]
    for tag,path,delta in edits:
        d=deepcopy(data)
        o=d
        for k in path[:-1]:
            o=o[k]
        o[path[-1]]+=delta
        try:
            check(d)
        except ValueError as exc:
            print('rejected',tag,str(exc))
        else:
            raise RuntimeError('accepted alteration '+tag)

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('benchmark.json')
    obj=json.loads(path.read_text(),object_pairs_hook=no_duplicate,parse_float=reject_number,
                   parse_constant=reject_number)
    check(obj, True)
    negative_tests(obj)
