"""Independent continuum Schur algebra + finite constant-link overlap checks.
Deterministic configuration checks only: no physical probability or moment statement.
"""
import sympy as s
import numpy as np
from scipy.linalg import expm, polar, svdvals
I=s.I
p1=s.Matrix([[0,1],[1,0]]);p2=s.Matrix([[0,-I],[I,0]]);p3=s.diag(1,-1)
S=s.eye(2)+I*(p1+p2+p3);V=s.diag(0,2);W=s.diag(2,0)
assert s.simplify(S.conjugate().T*S-4*s.eye(2))==s.zeros(2)
C=V*S.inv()*W
assert C.rank()==1
assert s.simplify(s.trace(C.conjugate().T*C))==2
print('Exact continuum Weyl Schur leading block: rank one, nonzero singular value sqrt(2) for p0=1.')
# Physical period d=pi so p0=1; n integer and a=pi/n.
pauli=[np.array(p,dtype=complex) for p in (p1,p2,p3)]
si=[1j*p for p in pauli]+[np.eye(2,dtype=complex)]
gamma=[np.block([[np.zeros((2,2)),u],[u.conj().T,np.zeros((2,2))]]) for u in si]
for k in range(4):assert np.max(np.abs(gamma[k]@gamma[k]-np.eye(4)))<1e-14
Jz=np.diag([1,0,-1]).astype(complex)
Jx=np.array([[0,1,0],[1,0,1],[0,1,0]],dtype=complex)/np.sqrt(2)
Jy=np.array([[0,-1j,0],[1j,0,-1j],[0,1j,0]],dtype=complex)/np.sqrt(2)
assert np.max(np.abs(Jx@Jy-Jy@Jx-1j*Jz))<1e-14
for e,n in [(0.05,10**5),(0.02,10**6),(0.01,10**7)]:
    a=np.pi/n
    A=[Jz,Jz,Jz-np.sqrt(2)*e*Jy,Jz+np.sqrt(2)*e*Jx]
    X=-np.eye(12,dtype=complex)
    for gm,Am in zip(gamma,A):
        T=expm(1j*a*(Am-np.eye(3)))
        C=(T+T.conj().T)/2;sn=(T-T.conj().T)/(2j)
        X+=np.kron(np.eye(4),np.eye(3)-C)+1j*np.kron(gm,sn)
    U,_=polar(X);D=(np.eye(12)+U)/2
    h=svdvals(D)[::-1]
    # Weyl paired heights: each height has two spin partners, sorted increasingly.
    lower,upper=h[1],h[3]
    assert upper>5*lower
    assert 0.5<upper/(a*e*e)<1.0
    assert h[4]/a>0.5
    print(f'e={e:.3g}, n={n}: lower={lower:.6e}, upper={upper:.6e}, upper/(a e^2)={upper/(a*e*e):.6f}, first high/a={h[4]/a:.6f}')
print('3 deterministic finite constant-link overlap blocks passed; this is a numerical check of splitting, not a probability bound.')
