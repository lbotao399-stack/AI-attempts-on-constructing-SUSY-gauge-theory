"""Check the joint measured-step polynomial on a basis, including old contacts."""
from itertools import combinations
import numpy as np
from finite import close, eye, pfaffian, spin_j


def sign(a,b):
    return (-1)**sum((b % (1<<i)).bit_count() for i in range(a.bit_length()) if a & 1<<i)


def mult(f,g):
    h = np.zeros_like(f)
    for i in np.flatnonzero(f):
        for j in np.flatnonzero(g):
            if not i & j:
                h[i|j] += sign(int(i),int(j))*f[i]*g[j]
    return h


def mask(t):
    return sum(1<<int(k) for k in t)


def ext(A):
    # Rows are new variables, columns are old variables.
    n,m = A.shape
    E = np.zeros((2**n,2**m))
    for d in range(min(n,m)+1):
        for i in combinations(range(n),d):
            for j in combinations(range(m),d):
                E[mask(i),mask(j)] = np.linalg.det(A[np.ix_(i,j)])
    return E


def exponential(M):
    close(M,-M.T)
    n = len(M)
    h = np.zeros(2**n)
    for d in range(0,n+1,2):
        for i in combinations(range(n),d):
            h[mask(i)] = pfaffian(M[np.ix_(i,i)])
    return h


def left_exp(M):
    e = exponential(M)
    return np.stack([mult(e,f) for f in eye(len(e))], axis=1)


# Old equation, retained incident subtraction, four old coordinate sources.
# First two coordinate sources are also kept as previously observed labels.
J = spin_j[:2,:2]
K = np.kron(eye(2),J)
Q = np.hstack([3*eye(2)/5,-4*eye(2)/5])
close(Q @ K @ Q.T,J)
A = eye(6)
A[4:,2:] = Q/np.sqrt(3)
M = np.zeros((6,6))
M[:2,2:] = np.array([[1,-2,0,3],[-2,1,4,2]]) @ K
M -= M.T
M[2:,2:] = K/3
birth = np.zeros((6,6))
birth[4:,4:] = J/3
E = ext(A)
step = left_exp(birth) @ E @ left_exp(M)
total = A @ M @ A.T + birth
close(total[4:,4:],4*J/9)
close(total[2:4,4:],(K @ Q.T)[:2]/(3*np.sqrt(3)))
close(step, left_exp(total) @ E)
bad = total.copy()
bad[1,4:] = bad[4:,1] = 0
for change in (total-2*birth,bad):
    assert np.max(np.abs(step - left_exp(change) @ E)) > .1
for n in [1,3,9,27,81]:
    for h in [1,3,9,27,81]:
        close(sum(3**k for k in range(4) if 3**(k+1)<=min(n,h)), (min(n,h)-1)/2)
print("64 joint input monomials, old observations, mixed removals and 25 noise overlaps OK")
