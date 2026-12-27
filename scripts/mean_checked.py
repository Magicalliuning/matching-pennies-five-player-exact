from fractions import Fraction as F
for s,L,V,w in [(F(11,40),F(7,9),F(63,256),F(7,200)),(F(9,32),F(2,3),F(6,25),F(33,1000))]:
    t=V/6*(1-s)*(1+L*min((1-s)/(2+L*(1+s)),(1+s)/(4+L*(2-s))))
    print(t,t-w)
    if not (t>w):raise ValueError("constant failed: t>w")
a=F(4,21)
print('log allowance',F(7,40)-a+a*a/2-a**3/3)
if not (F(7,40)-a+a*a/2-a**3/3>0):raise ValueError("constant failed: F(7,40)-a+a*a/2-a**3/3>0")
if not (F(5,8)**3<F(21,25)**8):raise ValueError("constant failed: F(5,8)**3<F(21,25)**8")
print('closed')
