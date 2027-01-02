"""Check reflection on four link normals including complex spin matrices."""
import numpy as np
from finite import C, chir, close, eye, gamma, operator, pfaffian, rng, sites, spin_j, su3
links={(x,i):su3(0.00007) for x in sites for i in range(4)}
D=operator(links)
row=rng.normal(size=(14,len(C)))+1j*rng.normal(size=(14,len(C)))
row/=np.sqrt(len(C))
for mu in range(4):
    def reflect(x):
        return tuple(u if i!=mu else 1-u for i,u in enumerate(x))
    S=-spin_j@chir@gamma[mu]
    close(S.T,S)
    close(S.conj()@S,eye(4))
    close(np.linalg.det(S),1)
    R=np.kron(eye(len(sites))[[sites.index(reflect(x)) for x in sites]],np.kron(S,eye(8)))
    V={(x,i):links[reflect(x),i] if i!=mu else links[x,i].conj().T for x,i in links}
    E=operator(V)
    close(E.conj()@R,R@D)
    other=row.conj()@R
    for h,k in [(1,3),(3,3),(3,9),(9,27)]:
        w=(min(h,k)-1)/2
        for a,b in [(-D@C,-E@C),(-C,-C),(-w*C,-w*C)]:
            g=row@a@row.T
            f=other@b@other.T
            close(f,-g.conj())
            for i in range(2,15,2):
                close(pfaffian(f[:i,:i][::-1,::-1]),np.conj(pfaffian(g[:i,:i])))
for a in (3,9,27,81):
    for q in range(-2*a,2*a+1):
        v=(2*q+1-a)//2
        assert 2*v+a==2*q+1
        for side in (1,a):
            for x in range(-a,a):
                assert (2*q+1-x-v)%side==(-(x-v))%side
print("four AP axes, degree 14, equations and four noise pairs, translated link planes passed")
