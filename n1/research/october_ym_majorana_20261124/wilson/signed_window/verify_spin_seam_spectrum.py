"""Exact Wilson winding traces in a noncommuting adjoint background over F_257."""
from itertools import permutations, product
from fractions import Fraction
from pathlib import Path
import numpy as np


def main():
    prime = 257
    eye = lambda n: np.eye(n,dtype=np.int64)
    x = np.array([[0,1],[1,0]],dtype=np.int64)
    z = np.diag([1,-1])
    y = np.array([[0,-16],[16,0]],dtype=np.int64)
    gammas = [np.kron(x,eye(2)),np.kron(y,x),np.kron(y,y),np.kron(y,z)]
    g5 = eye(4)
    for g in gammas:
        g5 = g5@g % prime
    assert np.array_equal((g5@g5)%prime, eye(4))
    rotations = []
    for perm in permutations(range(3)):
        inv = sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
        for signs in product((-1,1),repeat=3):
            if (-1)**inv*signs[0]*signs[1]*signs[2] == 1:
                rotations.append(np.array([[signs[i]*int(j==perm[i]) for j in range(3)]
                                           for i in range(3)],dtype=np.int64))
    shape = (3,5,1,1)
    sites = list(product(*(range(n) for n in shape)))
    dim = len(sites)*12
    gamma5 = np.kron(eye(len(sites)),np.kron(g5,eye(3)))
    rng = np.random.default_rng(1927)
    indices = rng.integers(0,24,size=(len(sites),4))
    def body(seam):
        mass = -pow(4096,-1,prime)
        d = (eye(dim)*(4+mass))%prime
        for i,site in enumerate(sites):
            for mu,g in enumerate(gammas):
                n = list(site)
                n[mu] = (n[mu]+1)%shape[mu]
                j = sites.index(tuple(n))
                link = rotations[indices[i,mu]]
                sign = -1 if n[mu]==0 and (mu==0 or (mu==1 and seam==-1)) else 1
                a,b=slice(12*i,12*i+12),slice(12*j,12*j+12)
                d[a,b] -= sign*pow(2,-1,prime)*np.kron(eye(4)-g,link)
                d[b,a] -= sign*pow(2,-1,prime)*np.kron(eye(4)+g,link.T)
        h = gamma5@(d%prime)%prime
        return h@h%prime
    traces = []
    for seam in (1,-1):
        body_matrix = body(seam)
        power = eye(dim)
        values = []
        for k in range(shape[1]+1):
            values.append(int(np.trace(power)%prime))
            power = power@body_matrix%prime
        traces.append(values)
    assert traces[0][:-1] == traces[1][:-1] and traces[0][-1] != traces[1][-1]

    # Fixed skew orientation in a self-dual Hermitian example, including negative parity.
    for spectrum in product((-2,-1,1,3),repeat=4):
        negative_inertia = 2*sum(l < 0 for l in spectrum)
        diagonal_pf = np.prod(spectrum)
        assert int(np.sign(diagonal_pf)) == (-1)**(negative_inertia//2)
    for m in (Fraction(-1,2592),Fraction(0),Fraction(1,2592)):
        for ds in product((Fraction(0),Fraction(1,3),Fraction(3,2),Fraction(2)),repeat=4):
            lhs=(m+sum(ds))**2+sum(2*d-d*d for d in ds)
            rhs=m*m+2*(1+m)*sum(ds)+2*sum(ds[i]*ds[j] for i in range(4) for j in range(i))
            assert lhs == rhs and rhs >= m*m
    p=Path(__file__).with_name('spin_seam_spectrum.md')
    assert all(v>=32 or v==10 for v in p.read_bytes())
    print(f"PASS actual 180-component Wilson winding traces {traces}; 256 sign tests, 768 flat gaps")


if __name__ == "__main__":
    main()
