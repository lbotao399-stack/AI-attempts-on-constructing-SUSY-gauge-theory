import itertools
import numpy as np
X=np.array([[0,1],[1,0]]); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1]); I=np.eye(2)
g=np.array([np.kron(X,I),np.kron(Y,I),np.kron(Z,X),np.kron(Z,Y)])
m=1/216
c=9
alias=np.array(list(itertools.product(range(3),repeat=4)))
for n in ([0,0,0,0],[.5,2,0,4],[8,7,1,3]):
    p=(2*np.pi/(3*c))*(n+c*alias)
    A=m+np.sum(1-np.cos(p),axis=-1); s=np.sin(p); H=A*A+np.sum(s*s,axis=-1)
    w=np.prod((1+2*np.cos(p))/3,axis=-1)
    G=np.einsum('n,nij->ij',w*w/H,A[:,None,None]*np.eye(4)-1j*np.einsum('nu,uij->nij',s,g))
    Q=np.kron(w[None,:],np.eye(4)); M=Q.T@Q+0j
    for i in range(81): M[4*i:4*i+4,4*i:4*i+4]+=A[i]*np.eye(4)+1j*np.einsum('u,uij->ij',s[i],g)
    l=np.log(np.abs(np.diag(np.linalg.qr(M,mode="r")))).sum(); zp,lp=np.linalg.slogdet(np.eye(4)+G)
    assert np.isfinite(l) and abs(zp-1)<1e-12
    assert abs(l-(2*np.log(H).sum()+lp))<1e-10
    assert np.max(abs((3*np.eye(4)-3*Q@np.linalg.solve(M,Q.T))-3*np.linalg.inv(np.eye(4)+G)))<1e-11
print('PASS direct 324x324 comparison in three sectors including neutral AP and mixed aliases')
