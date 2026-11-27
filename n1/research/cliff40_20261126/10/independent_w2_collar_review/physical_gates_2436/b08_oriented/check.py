from fractions import Fraction as F
def W(a,b):return b**11*a**21+b**9*a**23
def q(a,b):return F(b*b-a*a,b*b+a*a)
def d(a,b):return b**11*a**21-b**9*a**23
for a,b in [(2,1),(3,2),(7,11),(0,2)]:
    assert W(a,b)*q(a,b)==d(a,b)
    assert q(a,b)==-q(b,a)
a,b=2,1
assert q(a,b)+q(b,a)==0
assert W(a,b)*q(a,b)+W(b,a)*q(b,a)==3*(2**9-2**21)
phys=3*F(2**9-2**21,2*(2**36+1))
assert phys<0
# Check sign-certified u functional with exact independent first moments and box margins.
t=(F(19,20),F(21,100)); u=(F(1),F(1,5)); r=(F(-2,5),F(99,100))
p=t[0]*r[1]-t[1]*r[0]; z=u[0]*r[1]-u[1]*r[0]
assert abs(p-z)<=abs(t[0]-u[0])*abs(r[1])+abs(t[1]-u[1])*abs(r[0])
print("PASS native AP arc algebra, antisymmetric signed companion and raw-symmetrization countercontrol", phys)
