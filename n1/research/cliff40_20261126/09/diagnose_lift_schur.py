"""Finite floating diagnostic only; the analytic energy proof is not inferred from this."""
import itertools
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
L=3
cs=(2,1,1,1)
fs=tuple(L*n for n in cs)
coarse=list(itertools.product(*(range(n) for n in cs)))
fine=list(itertools.product(*(range(n) for n in fs)))
ci={x:i for i,x in enumerate(coarse)}
fi={x:i for i,x in enumerate(fine)}
I=np.eye(2,dtype=complex); Z=np.zeros((2,2),complex)
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]],complex),np.diag([1,-1]).astype(complex)]
gamma=[np.block([[Z,I],[I,Z]])]+[np.block([[Z,-1j*s],[1j*s,Z]]) for s in sig]
for a in range(4):
    for b in range(4):assert np.allclose(gamma[a]@gamma[b]+gamma[b]@gamma[a],2*np.eye(4)*(a==b))
def adj(q):
    a,b,c,d=np.array(q,float); u=np.array([b,c,d]); x=np.array([[0,-d,c],[d,0,-b],[-c,b,0]])
    return (a*a-u@u)*np.eye(3)+2*np.outer(u,u)+2*a*x
rot=[adj((3/5,4/5,0,0)),adj((5/13,0,12/13,0)),adj((8/17,0,0,15/17)),np.eye(3)]
V={(x,mu):rot[(ci[x]+mu)%4] for x in coarse for mu in range(4)}
def shift(x,mu,shape):
    y=list(x);y[mu]=(y[mu]+1)%shape[mu];return tuple(y)
def link(x,mu,coarseflag):
    if coarseflag:
        o=V[x,mu]; seam=-1 if mu==0 and x[0]==cs[0]-1 else 1
    else:
        root=tuple(v//L for v in x)
        # Cross a cell face even at a periodic self-neighbor.
        o=V[root,mu] if x[mu]%L==L-1 else np.eye(3)
        seam=-1 if mu==0 and x[0]==fs[0]-1 else 1
    return seam*o
def matrices(sites,idx,shape,coarseflag):
    n=12*len(sites)
    Ts=[];Ds=[]
    for mu in range(4):
        rows=[];cols=[];tv=[];dv=[]
        for x in sites:
            y=shift(x,mu,shape); u=link(x,mu,coarseflag)
            t=np.kron(np.eye(4),u); d=np.kron(np.eye(4)-gamma[mu],u)
            for i in range(12):
                for j in range(12):
                    if t[i,j]!=0 or d[i,j]!=0:
                        rows.append(idx[x]*12+i);cols.append(idx[y]*12+j);tv.append(t[i,j]);dv.append(d[i,j])
        T=sp.coo_matrix((tv,(rows,cols)),shape=(n,n)).tocsc()
        D=sp.coo_matrix((dv,(rows,cols)),shape=(n,n)).tocsc()
        # Backward Wilson term has +gamma. Use the Hermitian skew combination.
        G=sp.kron(sp.eye(len(sites)),sp.kron(gamma[mu],np.eye(3)),format='csc')
        back=(sp.eye(n,format='csc')+G)@T.getH()
        Ts.append(T);Ds.append((D+back)/2)
    W=4*sp.eye(n,format='csc')-sum((T+T.getH())/2 for T in Ts)
    D=4*sp.eye(n,format='csc')-sum(Ds)
    assert np.max(np.abs((D+D.getH())/2-W))<1e-10
    return D,W,Ts
Df,Wf,Tf=matrices(fine,fi,fs,False)
Dc,Wc,Tc=matrices(coarse,ci,cs,True)
rows=[];cols=[]
for x in fine:
    r=tuple(v//L for v in x)
    for k in range(12): rows.append(ci[r]*12+k);cols.append(fi[x]*12+k)
Q=sp.coo_matrix((np.full(len(rows),L**-2),(rows,cols)),shape=(12*len(coarse),12*len(fine))).tocsc()
assert np.allclose((Q@Q.T).toarray(),np.eye(Q.shape[0]))
M=(Df+Q.T@Q).tocsc()
Y=sla.splu(M).solve(Q.T.toarray().astype(complex))
S=np.eye(Q.shape[0])-Q@Y
H=(S+S.conj().T)/2*L-Wc.toarray()/(2*L)
mineig=np.linalg.eigvalsh(H).min()
rng=np.random.default_rng(143)
res=[]
for _ in range(20):
    v=rng.normal(size=Q.shape[0])+1j*rng.normal(size=Q.shape[0])
    psi=Y@v; q=Q@psi
    lhs=np.vdot(v,S@v).real
    rhs=np.vdot(v-q,v-q).real+np.vdot(psi,Wf@psi).real
    res.append(abs(lhs-rhs))
assert mineig>=-1e-8 and max(res)<1e-8
print("4D finite coarse shape",cs,"fine shape",fs,"L",L,"thermal seam in axis 0")
print("min eigenvalue of Re(D#) - W_coarse/(2L)",float(mineig))
print("max energy identity residual (20 random vectors)",max(res))
print("FLOATING diagnostic only, not cutoff uniform or exact certificate")
