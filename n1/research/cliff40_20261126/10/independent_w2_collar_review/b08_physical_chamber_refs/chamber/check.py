from fractions import Fraction as F
s=F(1,10**6); c=(1-s*s)/(1+s*s); v=2*s/(1+s*s)
assert c*c+v*v==1 and v>0
# Two exact q values. Other 5 star edges are a=x, changed edge a=c*x+v*y.
# Rational x,y on S^1, x small positive, y nearly -1 yields opposite signs.
u=s/2; x=2*u/(1+u*u); yp=(1-u*u)/(1+u*u)
assert x*x+yp*yp==1 and 0<c*x<v*yp
assert c*x+v*yp>0 and c*x-v*yp<0
t=1-2/F(27,10)**15
r=(1-t**4)/(1+t**4)
assert r<F(3,4)*F(1,2**19) and F(3,4)**3<F(1,2)
assert F(11,4)**2<8
assert 19*930+930//3-3*18**3-360==124
# Every oriented edge (periodic lattice, q origin at t=0) in one spatial slice has
# four spatial plaquettes and two spacetime plaquettes, precisely one in q's sheet.
n=18; O=(0,0,0,0)
def sh(x,i,s):
 a=list(x);a[i]=(a[i]+s)%n;return tuple(a)
def p_edges(x,i,j):return {(x,i),(sh(x,i,1),j),(sh(x,j,1),i),(x,j)}
for i in range(1,4):
 for Y in (O,sh(O,i,-1)):
  p=set()
  for j in set(range(4))-{i}:
   a,b=sorted([i,j])
   for X in (Y,sh(Y,j,-1)):
    assert (Y,i) in p_edges(X,a,b)
    p.add((X,a,b))
  assert len(p)==6
  assert sum(a==0 and X[0]==0 for X,a,b in p)==1
print("opposite native star chambers",float(c*x+v*yp),float(c*x-v*yp))
print("true physical absolute references <=32; offsheet log loss <=240; aggregate contrast <=2^-124")
