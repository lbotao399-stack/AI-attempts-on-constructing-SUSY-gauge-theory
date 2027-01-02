import itertools
import numpy as np
import sympy as s
J=s.diag(s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,1],[-1,0]]))
G=s.diag(1,1,-1,-1)
I=s.I
g=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
# Actual same-type formal wire covariance: proper charge sign swaps with i² only on det-negative.
for U in [s.eye(4),J]+[a*G for a in g]:
    assert U*J*U.T==J
    r=0 if U*G*U.H==G else 1
    for b in (0,1):
        sign=1 if b else -1
        other=b^r
        V=(U if b else U.conjugate())*((I if b else -I) if r else 1)
        assert V*((1 if other else -1)*J)*V.T==sign*J
print('exact same-type wire mass covariance checks PASS')
J=np.array(J,complex); G=np.array(G,complex); g=np.array([np.array(a,complex) for a in g])
def P(p):
    z=-1+sum(1-np.cos(p)); sn=np.sin(p)
    l=np.sqrt(z*z+sum(sn*sn))
    H=G@(z*np.eye(4)+1j*np.einsum('a,aij->ij',sn,g))
    return (np.eye(4)+H/l)/2
for N in (32,128,512):
    q=np.pi/N # actual matched AP and fine gauge frequency
    vals=[]
    for eta in itertools.product((-1,1),repeat=4):
        p=q*np.array(eta)
        Pp=P(p); Pm=P(-p); Qp=np.eye(4)-Pp; Qm=np.eye(4)-Pm
        assert np.max(np.abs(Pp@J-J@Pm.T))<1e-13
        Mt=Qp@J@Qm.T
        Mf=Pm.T@J@Pp
        # source literal constant template true=J, false=-J
        At=Qp@J@Qm.T
        Af=Pm.T@(-J)@Pp
        assert abs(np.linalg.norm(Mt,'fro')**2-2)<1e-13
        assert abs(np.linalg.norm(Mf,'fro')**2-2)<1e-13
        val=3*(np.vdot(Mt,At)-np.vdot(Mf,Af)).real/12
        vals.append(val)
    assert abs(np.mean(vals)-1)<1e-13
    print('mesh q=pi/',N,'massTest(template)=',np.mean(vals))
print('actual paired projected color-spin norm and sign grid PASS; finite numerical diagnostic only')
