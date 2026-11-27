from pathlib import Path
from itertools import combinations
import hashlib, json, sys, numpy as np
sys.dont_write_bytecode=True
from scipy.linalg import cho_factor, cho_solve, expm
def kernel(B,A,a,f):
    cB=cho_factor(B,lower=True)
    logB=2*np.log(np.diag(cB[0]).real).sum()
    Minv=B/a
    # R=M^-1+A† M^T A/a². Original B is real-symmetric.
    R=Minv+A.conj().T@cho_solve(cB,A)/a
    assert np.max(abs(R-R.conj().T))<1e-11
    cR=cho_factor(R,lower=True)
    logR=2*np.log(np.diag(cR[0]).real).sum()
    logM=len(B)*np.log(a)-logB
    lw=logB+0.5*(logM+logR)
    p=cho_solve(cR,f)
    assert np.isfinite(lw) and np.isfinite(p).all()
    assert np.linalg.norm(R@p-f)<1e-10*max(1,np.linalg.norm(f))
    return lw,p
def fock_check():
    q=4
    c=[]
    for i in range(q):
        C=np.zeros((1<<q,1<<q),complex)
        for s in range(1<<q):
            if (s>>i)&1:C[s^(1<<i),s]=(-1)**((s&((1<<i)-1)).bit_count())
        c.append(C)
    a=.25
    B=np.array([[1.2,.1,.05,0],[.1,1.1,.02,.05],[.05,.02,.95,0],[0,.05,0,1.07]])
    A=np.array([[0,1+2j,2-1j,0],[-1-2j,0,1j,2],[ -2+1j,-1j,0,1], [0,-2,-1,0]])/20
    M=a*np.linalg.inv(B)
    pair=sum(c[i].conj().T@c[j].conj().T*(-A.conj().T[i,j])/(2*a) for i in range(q) for j in range(q))
    Eadj=expm(pair)
    masks=[[i for i in range(q) if s>>i&1] for s in range(1<<q)]
    G=np.zeros_like(Eadj)
    for s,u in enumerate(masks):
        for t,v in enumerate(masks):
            if len(u)==len(v):G[s,t]=np.linalg.det(M[np.ix_(u,v)])
    F=np.linalg.det(B)*Eadj.conj().T@G@Eadj
    lw,p=kernel(B,A,a,np.eye(q))
    ref=[1<<i for i in range(q)]
    err=np.max(abs(np.exp(lw)*p-F[np.ix_(ref,ref)]))
    assert err<2e-14,err
    return float(err)
def native(directory):
    for n,s in [('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'),
                ('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d')]:
        assert hashlib.sha256((directory/n).read_bytes()).hexdigest()==s
    sys.path.insert(0,str(directory))
    from wilson_gauge import geometry, curvature, adjoint
    from ward_sample import BIVECTOR
    geo=geometry(6);xyz,fw,bw=geo
    U=np.zeros((6**4,4,4)); U[:,:,0]=1
    U[0,1]=[3/5,0,0,4/5] # fixed noncentral spatial link, not sampled
    F,_=curvature(U,geo)
    F=F[:216,3:]
    f=np.einsum('xpi,pb->xib',F,BIVECTOR[3:,2,2:]).conj().reshape(-1)
    G=adjoint(U[:216])
    H=np.zeros((648,648));Ps=[]
    eps=np.array([[0,1],[-1,0]])
    pauli=(np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]))
    A=np.zeros((1296,1296),complex)
    a=.25
    for i in (1,2,3):
        T=np.zeros_like(H)
        for x in range(216):
            y=int(fw[x,i]);T[3*x:3*x+3,3*y:3*y+3]=G[x,i]
        H+=T+T.T
        A+=1j*(a/2)*np.kron(T-T.T,eps@pauli[i-1])
    assert np.max(abs(A+A.T))==0 and abs(np.trace(H@H)-3888)<1e-9
    B=np.eye(1296)-(a/2)*np.kron(H,np.eye(2))
    lw,p=kernel(B,A,a,f)
    n=float(np.vdot(f,f).real); u=np.vdot(f,p)
    assert n>.1 and u.real>0 and abs(u.imag)<1e-12
    return dict(q=len(B),bare_mass='0',deterministic_one_spatial_noncentral_link=True,
        clover_f_norm_squared=n,log_F11_prefactor=float(lw),
        quadratic_R_inverse=float(u.real),log_positive_f_F11_f=float(lw+np.log(u.real)))
# This Mac BLAS can leave spurious status flags after matrix multiplies;
# each result is independently checked for finiteness and an actual residual.
with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
    out=dict(status='PASS',direct_Fock_q4_abs_max_error=fock_check(),
        native_N6=native(Path(sys.argv[1])),scope='pointwise F11 only; no K integral or thermal ratio',actual_ABS_sign=False)
print(json.dumps(out,indent=2))
