"""Literal Paper C/Gamma and the native J=-C Gamma: full finite heat words."""
import itertools, math
import numpy as np
from scipy.linalg import expm
rng=np.random.default_rng(305)
C=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]],complex)
G=np.diag([1,1,-1,-1])
J=-C@G
Ddim=4; Fdim=1<<Ddim
cre=[]
for i in range(Ddim):
    a=np.zeros((Fdim,Fdim),complex)
    for v in range(Fdim):
        if not ((v>>i)&1):a[v|(1<<i),v]=(-1)**((v&((1<<i)-1)).bit_count())
    cre.append(a)
rem=[a.conj().T for a in cre]
raw=[rem[i]+sum(J[i,j]*cre[j] for j in range(Ddim)) for i in range(Ddim)]
vac=np.eye(Fdim,dtype=complex)[:,0]
omega=(J[0,1]*cre[0]@cre[1])@vac
def pair(k):
    return sum(.5*k[i,j]*cre[i]@cre[j] for i in range(Ddim) for j in range(Ddim))
def pf(A):
    n=A.shape[0]
    if n==0:return 1+0j
    if n%2:return 0j
    return sum((-1)**(j+1)*A[0,j]*pf(A[np.ix_(I,I)]) for j in range(1,n) for I in [[k for k in range(1,n) if k!=j]])
orientation=pf(C)
checks=0
for _ in range(20):
    H=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4));H=(H+H.conj().T)/2
    H=(H+J@H.conj()@np.linalg.inv(J))/2
    H-=np.trace(H)/4*np.eye(4)
    assert np.linalg.norm(H@J-J@H.conj())<1e-10
    for s in (0.,.1,.7,1.5):
        R=expm(2*s*H)
        K=R@J
        assert np.linalg.norm(K.T+K)<1e-8
        state=expm(pair(K))@vac
        D=(np.diag([0,0,1,1])+np.diag([1,1,0,0])@R)@np.linalg.inv(np.eye(4)+R)
        A=C@D
        assert np.linalg.norm(A.T+A)<1e-9
        k=np.prod(np.cosh(s*np.linalg.eigvalsh(H)))**.5
        escalar=np.exp(s*np.abs(np.linalg.eigvalsh(H)).sum()/2)
        assert abs(k/(escalar*(np.linalg.det(np.eye(4)+expm(-2*s* (np.linalg.eigh(H)[1]*np.abs(np.linalg.eigh(H)[0]))@np.linalg.eigh(H)[1].conj().T))**.5)/4)-1)<1e-8
        for degree in range(5):
            for I in itertools.combinations(range(4),degree):
                Ic=[i for i in range(4) if i not in I]
                word=list(I)+Ic
                sign=(-1)**sum(word[i]>word[j] for i in range(4) for j in range(i+1,4))
                rawcoeff=sign*pf(A[np.ix_(Ic,Ic)])/orientation
                fs=state.copy()
                for i in reversed(I): fs=1j*raw[i]@fs
                native=np.vdot(omega,fs)
                assert abs(native-2**(Ddim//2)*k*rawcoeff)<1e-8*(1+abs(native)),(I,s,native,rawcoeff)
                checks+=1
print(f"PASS {checks} actual Paper-spin native/raw heat word coefficient checks")
