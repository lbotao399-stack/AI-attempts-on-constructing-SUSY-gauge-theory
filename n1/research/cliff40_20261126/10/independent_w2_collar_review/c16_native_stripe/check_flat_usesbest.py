"""Exact combinatorics on the genuine 48→16 compensated flat seam pattern."""
from itertools import product
from fractions import Fraction as F
c=16; f=3*c
# Canonical roots 3*x, fine temporal branch 0..47 and seam 47→0.
# All q_e on cover-flat input equal the ordered root→root holonomy.
def q_angle_tag(x0,axis):
    return int(axis==0 and any((3*x0+j)%f==f-1 for j in range(3)))
all_q=[q_angle_tag(x[0],axis) for x in product(range(c),repeat=4) for axis in range(4)]
stripe=[q_angle_tag(x0,0) for x0,x1,x2,x3 in product(range(c),repeat=4) if x1%2==0]
N=len(stripe); X=sum(stripe); Y=N-X
assert (len(all_q),sum(all_q),N,X,Y)==(262144,4096,32768,2048,30720)
# A=i sigma3, tau(A Q^-1)=1 exactly on Q=A and 0 on Q=I.
# This is conditional E X² at fixed actual (U,s), not a physical moment.
assert X**2==4194304
# identity is obtained by replacing the seam holonomy with I, no pointwise odd response.
assert len(stripe)==32768
print({'stripe_bonds':N,'seam_overlap':X,'Y':Y,'conditional_X2':X**2,'conditional_variance':0})
