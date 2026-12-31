#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import sympy as s
I=s.I
eps=s.Matrix([[0,1],[-1,0]])
C=s.diag(-eps,eps)
g4=s.kronecker_product(s.Matrix([[0,1],[1,0]]),s.eye(2))
S=g4*C.inv()
assert S==S.T and S[0,3]==S[3,0]==-1 and S[0,0]==S[3,3]==0
t=[0,1,2,3]
spin=[0,3,0,3]
match=[(((0,1),(2,3)),1),(((0,2),(1,3)),-1),(((0,3),(1,2)),1)]
# Strip positive overall constants kappa and 4/pi^2.
b=lambda a,b:F(1,abs(t[a]-t[b])**4)
def f(a,b):
    # t_a<t_b in every listed pair
    return F(int(S[spin[a],spin[b]]),abs(t[a]-t[b])**3)
bos={m:b(m[0][0],m[0][1])*b(m[1][0],m[1][1]) for m,_ in match}
ferm={m:sg*f(*m[0])*f(*m[1]) for m,sg in match}
assert list(bos.values())==[F(1),F(1,256),F(1,81)]
assert list(ferm.values())==[F(1),F(0),F(1,27)]
total=F(0)
disconnected=F(0)
for mb,mf in product(bos,ferm):
    color=sum(all(c[a]==c[d] for a,d in (*mb,*mf)) for c in product(range(3),repeat=4))
    assert color==(9 if mb==mf else 3)
    total+=color*bos[mb]*ferm[mf]
    if mb==mf: disconnected+=color*bos[mb]*ferm[mf]
con=total-disconnected
assert con==3*(F(1,256)+F(1,81)+F(1,27)*(1+F(1,256)))>0
print('PASS literal C_old free F12 X alternating-spin odd four-point: scaled connected =',con)
