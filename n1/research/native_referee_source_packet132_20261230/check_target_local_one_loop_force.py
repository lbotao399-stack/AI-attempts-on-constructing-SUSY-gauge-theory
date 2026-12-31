"""Check the signed chain-rule identity for the local Gaussian saddle force.
No lattice estimates are assumed or verified by this finite polynomial check.
"""
import itertools,random
from fractions import Fraction as F
import sympy as sp
rng=random.Random(12030)
n=3
for _ in range(40):
    M=sp.Matrix(n,n,lambda i,j:rng.randint(-3,3))
    H=M.T*M+sp.eye(n); C=H.inv()
    j=sp.Matrix(n,1,lambda i,k:rng.randint(-3,3))
    u=sp.Matrix(n,1,lambda i,k:rng.randint(-3,3))
    S2=sp.Matrix(n,n,lambda i,k:rng.randint(-3,3)); S2=S2+S2.T
    vals={t:rng.randint(-3,3) for t in itertools.combinations_with_replacement(range(n),3)}
    T=lambda i,k,l:vals[tuple(sorted((i,k,l)))]
    t=sp.Matrix(n,1,lambda i,_:sum(T(i,k,l)*C[k,l] for k in range(n) for l in range(n)))
    A_prime=-C*u
    H_prime=S2+sp.Matrix(n,n,lambda i,k:sum(T(i,k,l)*A_prime[l] for l in range(n)))
    via_chain=-sp.trace(C*H_prime)/2+(j.T*A_prime)[0]
    via_ibp=-(u.T*C*(j-t/2))[0]-sp.trace(C*S2)/2
    assert sp.simplify(via_chain-via_ibp)==0
print("PASS exact symmetric third tensor/Haar saddle-force sign identity: 40 rational cases")
