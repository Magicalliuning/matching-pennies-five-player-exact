#!/usr/bin/env python3
"""Rational interval proof for the three-hub case with no bridging degree-2 players."""
import sys
N=1<<24
def up(x,k=1):
    return (x+N**k-1)//N**k
def lo(x,k=1):
    return x//N**k
def sqmax(x):return up(x*x)
def bounded(a):return a*250000 < 19321*N
def same(box):
    (x,X),(z,Z),(u,U)=box
    # Q=x^3, P=u L(x), a=z^3
    q=lo(x**3,2); Q=up(X**3,2)
    p=lo(u*(N-X)**2*(N+2*X),3);P=up(U*(N-x)**2*(N+2*x),3)
    a=lo(z**3,2); A=up(Z**3,2)
    # The actual expression is a P (Q + (1-P-Q)(1-a)^2+P(1-z^2)^3).
    Y=Q+up((N-p-q)*(N-a)**2,2)+up(P*(N-lo(z*z))**3,3)
    return bounded(up(A*P*Y,2))
def mixed(box):
    (a,A),(r,R),(s,S),(x,X),(c,C)=box
    C=min(C,sqmax(N-a))
    if c>C:return True
    m=N-up(A*R);M=N-lo(a*r)
    u=lo(r*r);U=up(R*R)
    C=min(C,sqmax(M))
    if c>C:return True
    # H=r^2+x s(1-r^2), T=(1-x)(1-a r)^2+(x-r^2)c
    h=U+up(X*S*(N-U),2)
    t=up((N-x)*M*M,2)+up((X-u)*(C if X>=u else c))
    if t<0:return True
    # W3 <= sqrt(1-s). Test the squared normalized product.
    if (A*h*t*250000)**2*(N-s) < 19321**2*N**7:return True
    # c=(1-mu_i)(1-mu_j), mu_i mu_j=a^2 and min(mu_i,mu_j)>=a r.
    if r>A and C*R<m*(r-A):return True
    # Derivative in r along constant H. LHS = RHS.
    l=r*(N-up(X*S))*max(0,lo(m*m)-C)
    L=R*(N-lo(x*s))*(sqmax(M)-c)
    b=s*(N-U)*(lo((N-X)*a*m,2)+lo(r*c))
    B=S*(N-u)*(up((N-x)*A*M,2)+up(R*C))
    if l>B or L<b:return True
    # Along that curve the second derivative must be nonpositive.
    f=2*N-A-3*up(A*R)
    if (N-S)*a*max(0,f)>S*C*(N+3*R):return True
    return False
def prove(kind,limit):
    if kind=='same':
        root=((0,N),(0,(99*N+99)//100),(0,N));test=same
    elif kind=='mixed':
        root=((0,N),)*5;test=mixed
    else:raise ValueError(kind)
    sizes=[1]*len(root)
    if kind=='mixed':sizes=[5,5,4,3,2]
    stack=[(root,0)];n=leaves=depth=0
    while stack:
        box,k=stack.pop();n+=1;depth=max(depth,k)
        if test(box):leaves+=1;continue
        i=max(range(len(box)),key=lambda j:(box[j][1]-box[j][0])*sizes[j])
        x,y=box[i];mid=(x+y)//2
        if n>=limit or mid==x:
            print('OPEN',kind,n,k,box)
            return False
        for r in ((x,mid),(mid,y)):
            stack.append((box[:i]+(r,)+box[i+1:],k+1))
    if n!=2*leaves-1:raise ValueError('tree')
    print('closed',kind,'nodes',n,'leaves',leaves,'depth',depth)
    return True
if __name__=='__main__':
    for kind in ['same','mixed']:
        if not prove(kind,3000000):sys.exit(1)
