from fractions import Fraction as F
from math import factorial
import json
L=12
D=sum((ell+1)**2 for ell in range(0,L+1,2))
assert D==455
e_envelope=sum(F(1,factorial(i)) for i in range(9))+F(1,factorial(9))*F(10,9)
assert e_envelope<F(68,25)
assert F(68,25)**96<10**42
eps=F(1,D*10**42)
assert eps>F(2,10**45)
print(json.dumps(dict(lattice=[6]*4,adjoint_hopping_skew_rank_upper=12,quaternion_even_degree_upper=12,Haar_kernel_dimension=D,beta=8,incident_plaquettes=6,conditional_energy_range=12,minorization_lower=str(eps),scope="one-link update only; no global mixing"),sort_keys=True))
