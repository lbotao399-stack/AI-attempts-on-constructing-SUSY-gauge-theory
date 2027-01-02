"""The 7-face spatial frame, conjugation parity, and one-face gamma moments."""
from itertools import product
from math import pi, sqrt
import numpy as np
from finite import col, close, adj, su3, eye


def shifted(x, direction):
    y = list(x)
    y[abs(direction)-1] += np.sign(direction)
    return tuple(y)


origin = (0,)*3
loops = []
for j in (2,3):
    for a,b in product((-1,1),repeat=2):
        x = origin
        loop = []
        for mu in (a,b*j,-a,-b*j):
            y = shifted(x,mu)
            loop.append(((min(x,y),abs(mu)), int(np.sign(mu))))
            x = y
        assert x == origin
        loops.append(loop)
loops = loops[:7]
edges = sorted({e for loop in loops for e,_ in loop})
curl = np.array([[dict(loop).get(e,0) for e in edges] for loop in loops])
assert np.linalg.matrix_rank(curl) == 7
assert np.all(np.sum((curl != 0) & (np.count_nonzero(curl,axis=0)==1),axis=1)>=2)


def columns(U):
    Z = []
    for loop in loops:
        W = eye(3)
        for e, sign in loop:
            W = W @ (U[e] if sign>0 else U[e].T.conj())
        Z.append((1j*np.einsum("aij,ji->a",col,W-W.T.conj())).real)
    return np.array(Z).T


def frame(Z):
    if np.linalg.matrix_rank(Z) != 7:
        return np.zeros((8,8))
    Q,R = np.linalg.qr(Z,mode="complete")
    Q[:,:7] *= np.sign(np.diag(R))
    Q[:,-1] *= np.sign(np.linalg.det(Q))
    return Q


C = -2*np.einsum('aij,bji->ab', col, col.conj()).real
close(np.linalg.det(C),-1)
close(frame(np.zeros((8,7))),0)
for k in range(25):
    U = {e:su3(.3) for e in edges}
    g = {x:su3(2.) for e in edges for x in (e[0], shifted(*e))}
    Y = {e:g[e[0]] @ U[e] @ g[shifted(*e)].T.conj() for e in edges}
    Z = columns(U)
    Q = frame(Z)
    close(np.linalg.det(Q),1)
    close(Q[:,0],Z[:,0]/np.linalg.norm(Z[:,0]))
    close(frame(columns(Y)),adj(g[origin]) @ Q)
    close(frame(columns({e:v.conj() for e,v in U.items()})),C @ Q @ np.diag([1]*7+[-1]))
rng = np.random.default_rng(814)
r = np.linalg.norm(rng.normal(size=(50000,8)),axis=1)/sqrt(2)
close(r.mean(),35*sqrt(pi)/32,.006)
close(np.mean(r*r),4,.006)
print("7 independent curl rows, 25 SU(3) gauge and conjugation tests, radial moments OK")
