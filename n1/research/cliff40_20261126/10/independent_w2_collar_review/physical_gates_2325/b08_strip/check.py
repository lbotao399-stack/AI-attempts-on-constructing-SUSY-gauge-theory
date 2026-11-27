import numpy as np

O = np.zeros((2, 2))
I = np.eye(2)
epsilon = np.array([[0, 1], [-1, 0]])
gamma0 = np.block([[I, O], [O, -I]])
pauli = [np.array([[0, 1], [1, 0]]), -1j * epsilon, np.diag([1, -1])]
gamma = [gamma0] + [
    np.block([[O, -1j * sigma], [1j * sigma, O]]) for sigma in pauli
]
C = np.block([[O, epsilon], [epsilon, O]])
gamma5 = gamma[0] @ gamma[1] @ gamma[2] @ gamma[3]
pin = [1j * gamma5 @ gm for gm in gamma]

assert np.array_equal(pin[1]@pin[2]@pin[3],-1j*gamma0)
assert np.array_equal((-1j*gamma0).T@C@(-1j*gamma0),C)
# 3-state exact cross-parity gate and two-step shift check; not original spectra.
P=np.diag([1,-1j,-1j]);F=np.diag([1,-1,-1]); assert np.array_equal(P@P,F)
up=np.zeros((3,3),dtype=object);up[1,0]=1
dn=up.T
for Z,t in ((up,-1j),(dn,1j)):
 assert np.array_equal(P@Z@P.conj().T,t*Z)
 assert np.array_equal(F@Z@F,-Z)
T=lambda n:np.diag([2**n,3**n,3**n]).astype(object)
A=up;B=dn
W=lambda t:np.trace(A@T(t-2)@B@T(36-t-2))
diff=W(13)-W(11)
assert diff==np.trace(A@T(9)@(T(2)@B-B@T(2))@T(21)) and diff!=0
assert all(2+(n-2)+2+(36-n-2)==36 for n in (11,12,13))
print('PASS exact Pin -i gamma0; crossed Fock/spatial parity; two 2-step strips, commutator and nonzero orientation')
