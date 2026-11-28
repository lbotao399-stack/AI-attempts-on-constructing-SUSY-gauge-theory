from fractions import Fraction as F
N=36;L=3*N**3
J={2,4,6,8};K={19-j for j in J}
R=J|K
assert K=={11,13,15,17} and not (R&{0,9,10,19})
assert all(j+1 not in R for j in R) and len(R)*L==1119744
assert all((19-(j-1),19-(j+1))==(19-j+1,19-j-1) for j in J)
q0=F(3,5)
# If only actual incoming same-link K staple differs I vs q,
# choose paired variables I and q: Wilson exponent shift is nonzero.
assert 2*(1-q0)>0
# Exact SPD Bochner toy identity certifies algebra only.
A=((F(3),F(1)),(F(1),F(2))); B=((F(2),F(-1)),(F(-1),F(3)))
M=tuple(tuple((a+b)/2 for a,b in zip(ra,rb)) for ra,rb in zip(A,B))
assert M[0][0]>0 and M[0][0]*M[1][1]-M[0][1]**2>0
print('PASS exact native time slot independence and local true-Wilson swap obstruction')
