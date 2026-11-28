from fractions import Fraction as F
def mul(x,y):
 a,b=x;c,d=y;return a*c+2*b*d,a*d+b*c
# n_c=4, L=3, P=(0,π/4,0,0), charged effective twists (0,π,0,0).
# In 1D massless: Re aggregate =1/2, Im aggregate = L*cot(P/2)/2.
L=3
h=F(3,2)
v=(F(L,2),F(L,2)) # cot(π/8)=1+sqrt(2)
u=mul(v,v)
rho2=((h*h+u[0])/L**2,u[1]/L**2)
assert rho2==(F(1),F(1,2))
# At P=(π,0,0,0) and L=3, p0=±π/3 and π: exact corner norm.
W=(F(4,9),F(4,9),F(1,9))
U=(F(1,2),F(1,2),F(2))
B2=(F(3,4),F(3,4),F(0))
assert sum(W)==1
assert sum(w*a/(a*a+b) for w,a,b in zip(W,U,B2))==F(1,2)
assert (h/L)**2==F(1,4)
# The fine massless D at the π corner's aliases is nonzero even though
# physical retained covariance tends to zero as L grows.
assert min(a*a+b for a,b in zip(U,B2))==1
print('Exact spatial-rescued AP twist ρ²=1+sqrt(2)/2; Wilson π-corner ρ²=1/4; fine block D min=1.')
