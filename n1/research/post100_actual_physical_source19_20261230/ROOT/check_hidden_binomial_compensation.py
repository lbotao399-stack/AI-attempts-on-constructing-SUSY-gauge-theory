from fractions import Fraction as F
from math import comb
ncheck=0
for x in range(2,13):
    w=F(1,x); p=w*w
    for M in range(1,25):
        for y in [F(0),F(1,17),F(-1,9),F(2,7),F(1,2)]:
            A=w*w+y*y; L=A/(w*w)
            Z=sum(F(comb(M,n))*p**n*(1-p)**(M-n)*L**n for n in range(M+1))
            Q=sum(F(comb(M,n))*p**n*(1-p)**(M-n)*F(n,M)*L**n for n in range(M+1))
            Q2=sum(F(comb(M,n))*p**n*(1-p)**(M-n)*F(n,M)*L**n for n in range(2,M+1))
            assert Z==(1+y*y)**M
            assert Q==p*L*(1+y*y)**(M-1)
            assert Q/Z==A/(1+y*y)
            assert Q2==Q-p*L*(1-p)**(M-1)
            d=2*y/A; h=2*w/A
            assert d*d+h*h==4/A
            assert Q/Z*d==2*y/(1+y*y)
            assert Q/Z*h==2*w/(1+y*y)
            assert Q/Z*(d*d+h*h)==4/(1+y*y)
            if y==0:
                assert Q2==p*(1-(1-p)**(M-1))
                ncheck+=1
            ncheck+=8
for e in [F(0),F(1,10),F(1,1000),F(-1,23)]:
    # u=(1,1,0), u'=(1,1+e,1)
    assert 2*(1+(1+e)**2+1)-(2+e)**2==2+e*e
    ncheck+=1
print(f'PASS: {ncheck} exact rational binomial/centered profile/Gram checks')
