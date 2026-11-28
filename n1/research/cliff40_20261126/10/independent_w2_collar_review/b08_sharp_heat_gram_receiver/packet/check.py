from fractions import Fraction as F
from itertools import product
n=0
for W,C,A,J,L2 in product(range(1,8),range(1,8),range(1,8),range(-5,6),range(1,8)):
    if A*C<J*J or L2*C<W*W:continue
    W,C,A,J,L2=map(F,(W,C,A,J,L2))
    x=W*J/C
    rad=(L2-W*W/C)*(A-J*J/C)
    assert rad>=0
    assert (x>0 and x*x>rad)==(J>0 and W*W*A>L2*(A*C-J*J))
    n+=1
print(f"PASS {n} exact feasible Gram states; sharp lower sign equals homogeneous polynomial gate")
