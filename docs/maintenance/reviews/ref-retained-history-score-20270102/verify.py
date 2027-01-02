from fractions import Fraction as F
from itertools import product
n=0
# Exact history with two steps, input-dependent Q encoded by conditional distributions, each bond has positive normalized fixed-input law.
# Score of an exponential tilt at t=0, arbitrary bounded integer price, centered per actual conditional batch.
for m1,m2 in product(range(1,4),repeat=2):
    p=F(1,3)
    for q0,q1 in product([F(1,5),F(2,3),F(3,4)],repeat=2):
        total=E1=E2=XY=V1=V2=V=F(0)
        for x in product((0,1),repeat=m1):
            w= p**sum(x)*(1-p)**(m1-sum(x))
            q=(q0,q1)[sum(x)%2]
            X=2*(sum(x)-m1*p)
            for y in product((0,1),repeat=m2):
                a=w*q**sum(y)*(1-q)**(m2-sum(y))
                Y=2*(sum(y)-m2*q)
                total+=a;E1+=a*X;E2+=a*Y;XY+=a*X*Y
                V1+=a*X*X;V2+=a*Y*Y;V+=a*(X+Y)**2
        assert total==1 and E1==0 and E2==0 and XY==0 and V==V1+V2<=m1+m2
        n+=1
for L in range(3,25,2):
    for j in range(1,60):
        a=sum(F(4)**(1-k)*F(L)**(-4*k) for k in range(1,j+1))
        b=1/(F(L)**4-F(1,4))
        assert a==b*(1-(1/(4*F(L)**4))**j)
        n+=1
print(n,'exact conditional martingale and actual geometry geometric-series diagnostics; PASS (not SU2 numerical proof)')
