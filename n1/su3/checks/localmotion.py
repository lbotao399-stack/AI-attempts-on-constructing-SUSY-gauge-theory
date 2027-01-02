"""Check clover dependence and the 21-column contact lift, using actual curl rows."""
from itertools import combinations, product
import numpy as np
from finite import close

rng = np.random.default_rng(2137)
planes = list(combinations(range(4),2))
loops = []
for i,j in planes:
    for a,b in product((-1,1),repeat=2):
        loop = {}
        x = np.zeros(4,dtype=int)
        for mu,sign in ((i,a),(j,b),(i,-a),(j,-b)):
            y = x.copy()
            y[mu] += sign
            loop[(tuple(np.minimum(x,y)),mu)] = sign
            x = y
        loops.append(loop)
edges = sorted(set().union(*loops))
curl = np.array([[loop.get(e,0) for e in edges] for loop in loops])
private = np.count_nonzero(curl,axis=0)==1
assert np.all(np.count_nonzero(curl[:,private],axis=1)==2)
R = np.kron(np.eye(6),np.array([1,-1,-1,1])/4)
L = np.vstack((R,np.eye(24)[:7]))
assert np.linalg.matrix_rank(L@curl)==12
# Finite momentum quadrature in the calibrated units. The weights
# preserve all coordinate reflections and permutations exactly.
a = np.arange(6)
mom = np.array(list(product(a,repeat=4)))[1:] * np.pi/3
m = np.exp(1j*mom)
c = np.zeros((len(mom),24,4),complex)
for k,loop in enumerate(loops):
    for (x,mu),s in loop.items():
        c[:,k,mu] += s*np.exp(1j*(mom@x))
c /= np.linalg.norm(m-1,axis=1)[:,None,None]
cov = np.einsum("nac,nbc->ab",c,c.conj()).real/len(mom)
assert np.linalg.eigvalsh(cov).min()>0
close(cov.diagonal(),.5)
M = L@cov@L.T
close(M[:6,:6],np.eye(6)*M[0,0])
close(M[6,:6],M[0,:6])
# Draw the input with the exact constraint. Estimate only to
# stress the algebra. Symmetrize A on the two-form coordinates.
z = rng.normal(size=(4096,8,24))@np.linalg.cholesky(cov).T
Y = z@R.T
u,_,v = np.linalg.svd(Y,full_matrices=False)
P = u@v
Q,r = np.linalg.qr(z[:,:,:7],mode='complete')
Q[:,:,:7] *= np.sign(np.diagonal(r,axis1=1,axis2=2))[:,None,:]
Q[:,:,7] *= np.sign(np.linalg.det(Q))[:,None]
W = np.concatenate([Y,P,Q,z[:,:,:1]],axis=2)
G = np.einsum("nai,naj->ij",W,W)/len(W)
assert np.linalg.eigvalsh(G).min()>1e-4
A = G[:12,:12]
G[:12,:12] = np.kron(np.einsum("aibi->ab",A.reshape(2,6,2,6))/6,np.eye(6))
G[:12,19] = G[19,:12] = 0
G[:12,20] = G[20,:12] = A[0,:]
assert np.linalg.eigvalsh(G).min()>1e-4
J = np.linalg.solve(A,G[:12,12:])
def lift(r):
    two = np.array([[r[i,k]*r[j,l]-r[i,l]*r[j,k] for k,l in planes] for i,j in planes])
    S = np.kron(np.eye(2),two)
    T = np.eye(21)
    T[:12,:12] = S
    T[:12,12:] = (S-np.eye(12))@J
    close(T.T@G@T,G)
    close(T[:12,20],S[:,0]-np.eye(12)[:,0])
    close(T[:,19],np.eye(21)[:,19])
    return T

def rot():
    r = np.linalg.qr(rng.normal(size=(4,4)))[0]
    r[:,0] *= np.linalg.det(r)
    return r
for _ in range(40):
    r,s = rot(),rot()
    close(lift(r)@lift(s),lift(r@s))
print("24 private curl pivots, linear rank 12/13, sampled Gram 21, 40 rotation laws passed")
