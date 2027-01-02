from fractions import Fraction as F
from itertools import product
n=0
for c0,mu,t,m,M,ell in product((F(1,9),F(1),F(7)),(F(0),F(1,13),F(2)),(F(1,11),F(1),F(5)),range(1,8),range(0,8),(F(0),F(1,2),F(1))):
    c=c0/16
    mp=mu/8
    E=c0*t*t*m/8+mp*t*M
    L=ell*c0*t*t*m/32
    assert E-L>=c*t*t*m+mp*t*M+c0*t*t*m/32
    for beta in (F(1,10),F(1),F(99)):
        pressure=beta*c*t*t/2
        assert beta*(E-L)-pressure>=beta*c*t*t*m/2+beta*mp*t*M if m==1 else beta*(E-L)-pressure*m>=beta*c*t*t*m/2+beta*mp*t*M
        n+=1
n2=0
for chi,flag,q,eligible,c,h in product([F(i,4) for i in range(5)],(0,1),(0,1),(0,1),[F(i,4) for i in range(5)],[F(i,4) for i in range(5)]):
    vals=[1-chi if flag else chi, chi, q if eligible else 1, c, c*h]
    assert all(F(0)<=v<=1 for v in vals)
    n2+=1
print(f'guarded exact owner ledger {n}; five profile cap exact {n2}')
