"""Flat Bloch tests of the hard fibre and exact event-series identities."""
import itertools
from fractions import Fraction as F
import numpy as np

axes = range(4)
sites = list(itertools.product(range(3), repeat=4))
def free(x, mu):
    return any(x[mu+1:]) if x[mu]<2 else any(x[:mu]+x[mu+1:])
index = {(x, mu): j for j,(x,mu) in enumerate(
    (e for e in itertools.product(sites,axes) if free(*e)))}
assert len(index) == 240
def linear_faces(phase):
    matrix = np.zeros((486,240),complex)
    for r,(x,(mu,nu)) in enumerate(itertools.product(sites,itertools.combinations(axes,2))):
        for i,j,sign in [(mu,nu,1),(nu,mu,-1)]:
            if (x,i) in index:
                matrix[r,index[x,i]] += sign
            y = x[:i]+((x[i]+1)%3,)+x[i+1:]
            if (y,j) in index:
                matrix[r,index[y,j]] += sign*(phase[i] if x[i]==2 else 1)
    return matrix
angles=np.array([[0.36,0.58,-.44,.62],[.95,-.12,.03,.84]])
angles=np.vstack((angles,-angles.sum(axis=0)))
stats=[]
for momentum in [np.zeros(4),np.array([0,np.pi,0,np.pi])]:
    for i,j in [(0,0),(1,1),*itertools.permutations(range(3),2)]:
        d=linear_faces(np.exp(1j*(momentum+angles[i]-angles[j])))
        spectrum=np.linalg.eigvalsh(2*d.conj().T@d)
        assert spectrum.min()>0.001 and spectrum.max()<48
        stats.append(spectrum.min())
assert len(stats)==16
# Ordinary repeated powers in log(1+p*t) summed at -1.
p=F(1,7)
terms=[-p**j/j for j in range(1,15)]
assert sum(terms)<-p and abs(sum(terms)-np.log(float(1-p)))<1e-12
assert 240*8==1920 and 486*6==2916 and 81*32//2==1296
print('OK | both Cartan and six root modes at two momenta, min Hessian %.6f, rare log'%min(stats))
