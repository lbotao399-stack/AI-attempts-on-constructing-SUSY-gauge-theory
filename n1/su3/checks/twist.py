"""One magnetic pair, seam corner, colour characters, isolated momenta."""
import numpy as np
from finite import adj, su3, eye, close, col
from itertools import product

z=np.exp(2j*np.pi/3)
A=np.diag([1,z,z**2])
B=np.roll(eye(3),1,axis=0)
close(A@B,z*B@A)
close([np.linalg.det(u) for u in (A,B)],1)
R,T=adj(A),adj(B)
close(R@T,T@R)
close(R.T@R,eye(8))
close(T.T@T,eye(8))
basis=[]
for p,q in product(range(3),repeat=2):
    if p==q==0:
        continue
    X=np.linalg.matrix_power(A,p)@np.linalg.matrix_power(B,q)
    v=np.einsum('aij,ji->a',col,X)*np.sqrt(2/3)
    close(R@v,z**q*v)
    close(T@v,z**(-p)*v)
    basis.append(v)
    assert any(k%3 for k in (q,-p))
    for n in (32,96,288):
        assert min(abs(q+3*i)+abs(-p+3*j) for i,j in product(range(-1,2),repeat=2))>=1
        phase=2*np.pi*np.array([q,-p,0,0])/(3*n)
        close(np.exp(1j*n*phase),[z**q,z**(-p),1,1])
basis=np.array(basis)
close(basis.conj()@basis.T,eye(8))
for U,V,b in ((A,B,1),(B,A,-1)):
    for k in range(32):
        a,x,y,w=[su3(1) for _ in range(4)]
        f=a@U@x@V@(y@U).conj().T@(w@V).conj().T
        g=a@(U@x@U.conj().T)@(V@y.conj().T@V.conj().T)@w.conj().T
        close(f,z**b*g)
        # Last link view: gauge constrained crossing links, two spatial endpoints.
        xp=x@V
        yp=w@V
        close(np.trace(z**(-b)*U@xp@U.conj().T@yp.conj().T),
              np.trace((U@x@U.conj().T)@w.conj().T))
print("8 magnetic momenta, real commuting octet seams and 64 oriented fundamental corners passed")
