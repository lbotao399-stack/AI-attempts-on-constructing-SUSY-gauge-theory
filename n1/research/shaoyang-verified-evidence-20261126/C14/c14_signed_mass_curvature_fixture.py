"""Finite algebra only. Rectangular lift tests nonzero compression variance."""
import numpy as np
J = np.array([[2.,1.],[1.,0.],[0.,1.]])
X = np.diag([2.,3.,5.])
Y = np.diag([2.,5.,13.])   # subset sums of h_i² in three hole sectors
T = J.T @ J
lam,V=np.linalg.eigh(T)
U=J @ ((V/np.sqrt(lam))@V.T)
A=U.T@X@U
B=U.T@(X@X-Y)@U
C=U.T@X@(np.eye(3)-U@U.T)@X@U
np.testing.assert_allclose(A@A-B,U.T@Y@U-C,atol=1e-13)
assert np.linalg.norm(C)>0.1
N=5
p=lam**N/sum(lam**N)
rho=(V*p)@V.T
mu=np.trace(rho@A)
Ac=A-mu*np.eye(2)
def rp(s):
    return (V*p**s)@V.T
def mom(s):
    return np.trace(Ac@rp(s)@Ac@rp(1-s))
mid=N*sum(mom((j+.5)/N) for j in range(N))
trap=N*sum(mom(j/N) for j in range(N))
T1=-J.T@X@J
T2=J.T@(X@X-Y)@J
def power(k): return np.linalg.matrix_power(T,k)
Z=np.trace(power(N))
Z1=N*np.trace(T1@power(N-1))
Z2=N*np.trace(T2@power(N-1))+N*sum(np.trace(T1@power(r-1)@T1@power(N-1-r)) for r in range(1,N))
np.testing.assert_allclose(Z2/Z-(Z1/Z)**2,trap+N*np.trace(rho@(B-A@A)),atol=1e-12)
assert 0 < mid < trap
print("PASS: physical contact identity, midpoint/trapezoid and nonzero compression variance")
