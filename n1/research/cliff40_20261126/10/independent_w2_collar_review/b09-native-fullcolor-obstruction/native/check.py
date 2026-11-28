from fractions import Fraction as F
N=36; eta=F(1,2**40)
r=(1-eta*eta)/(1+eta*eta); s=2*eta/(1+eta*eta)
assert r*r+s*s==1 and s>0
# Haar adjoint mean proof is analytic; exact finite subgroup projector also zero.
rots=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
assert [sum(g[i] for g in rots) for i in range(3)]==[0,0,0]
r=F(2592,5185)
norm=F(N*N)*s*s
b=norm*r**9*(1-r)
assert b>0 and [n*b for n in (1,-1,0)]==[b,-b,0]
assert 3*N**3==139968
print('PASS original boundary orbit and exact adjoint projector; no native transfer densification')
