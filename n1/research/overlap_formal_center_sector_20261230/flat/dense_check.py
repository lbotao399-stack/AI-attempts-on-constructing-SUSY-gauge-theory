"""Optional floating diagnostic on all ten cuts, independent of the symbolic replay."""
import itertools
import numpy as np

axes = range(4)
n = 2
t = 2.0**-12
V = n**4
dim = 12*V
E = np.eye(2)
pauli = [np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
I, J = (-1j*p for p in pauli[:2])
upper = [-1j*p for p in pauli] + [E]
gamma = [np.block([[0*E, u], [u.conj().T, 0*E]]) for u in upper]
C = np.diag([1,1,-1,-1])
chir = np.kron(np.eye(V),np.kron(C,np.eye(3)))
sites = list(itertools.product(range(n),repeat=4))
P = np.kron(np.ones((V,1))/np.sqrt(V),np.kron(np.eye(4), np.eye(3)[:,2:3]))
Q = np.linalg.qr(P,mode='complete')[0][:,4:]


def one_cut(L):
    a,b = sorted(set(axes)-set(L))[:2]
    A = 3*np.eye(dim,dtype=complex)
    for row,x in enumerate(sites):
        phase = np.pi*sum(x[d] for d in L)/n
        for mu in axes:
            y = list(x)
            y[mu] = (y[mu]+1)%n
            col = sites.index(tuple(y))
            wrap = x[mu] == n-1
            U = (I if mu in L else J) if wrap else E
            f = np.cos(phase) if mu==a else np.sin(phase) if mu==b else 0.
            U = (np.cos(t*f/2)*E+np.sin(t*f/2)*J)@U
            R = np.array([[np.trace(p@U@q@U.conj().T)/2 for q in pauli] for p in pauli])
            R *= -1 if wrap else 1
            lo = slice(12*row,12*row+12)
            hi = slice(12*col,12*col+12)
            A[lo,hi] += np.kron((gamma[mu]-np.eye(4))/2,R)
            A[hi,lo] -= np.kron((gamma[mu]+np.eye(4))/2,R.conj().T)
    H = chir@A
    assert np.linalg.norm(H-H.conj().T)<1.e-12
    lam,B = np.linalg.eigh(H)
    assert np.min(np.abs(lam))>.9
    D = (np.eye(dim)+chir@(B*np.sign(lam))@B.conj().T)/2
    S = P.T@D@P-(P.T@D@Q)@np.linalg.solve(Q.T@D@Q,Q.T@D@P)
    w = len(L)-1
    r = np.sqrt(w*w+len(L))
    K = sum(gamma[j] for j in L)@gamma[a]@gamma[b]*(1+2/(r+w))/(2*(1+r)**2)
    return np.linalg.norm(S/t**2-K,ord=2)


if __name__=="__main__":
    errors = [one_cut(L) for m in (1,2) for L in itertools.combinations(axes,m)]
    print("NumPy",np.__version__,"splits",len(errors),"max spectral-norm error",max(errors))
    assert max(errors)<1.e-6
