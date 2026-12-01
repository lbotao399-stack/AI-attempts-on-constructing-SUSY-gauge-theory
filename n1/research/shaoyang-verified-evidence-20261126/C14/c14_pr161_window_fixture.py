"""Exact rechecks of the stated majorant at the original N42 cap."""
from fractions import Fraction as F
N=42
d=F(1,2592)
u=d+F(128,N**4)
assert N**8*d**5 < F(1,6)**5
rest=F(3,100)-N*u
assert rest>0 and N**8*u**5<rest**2
assert 5*F(8,5)/2==4
print("PASS: full N42 mass cap inside A=1/6 window, exact exponent bound <.03")
