import itertools as it
from fractions import Fraction as F
from math import isqrt
from collections import defaultdict
import numpy as np
from scipy.sparse.linalg import splu
from scipy.sparse import csc_matrix

def run(m):
    p=np.array([[0,1],[1,0]],complex)
    q=np.array([[0,-1j],[1j,0]],complex)
    r=np.diag([1,-1])
    eye=np.eye(2)
    gamma=[np.kron(p,p), np.kron(p,q), np.kron(p,r), np.kron(q,eye)]
    i4=np.eye(4)
    assert all(np.allclose(x@y+y@x, 2*i4 if i==j else 0) for i,x in enumerate(gamma) for j,y in enumerate(gamma))
    P={(mu,s):(i4-s*g)/2 for mu,g in enumerate(gamma) for s in [-1,1]}
    sites=list(it.product(range(-1,2),repeat=4))
    ix={x:i for i,x in enumerate(sites)}
    def idx(x): return slice(ix[x]*4,ix[x]*4+4)
    M=np.kron(np.ones((81,81))/81,np.eye(4)).astype(complex)+(4+m)*np.eye(324)
    outside=[]
    for x in sites:
        for (mu,s),v in P.items():
            y=tuple(a+(s if j==mu else 0) for j,a in enumerate(x))
            if y in ix:
                M[idx(y),idx(x)]-=v
            else:
                outside.append((y,x,v))
    lu=splu(csc_matrix(M))
    rows=[]
    for n in range(5):
        x=(1,)*n+(0,)*(4-n)
        rhs=np.zeros((324,4),complex)
        rhs[idx(x)]=i4
        a=lu.solve(rhs)
        err=np.max(np.abs(M@a-rhs))
        assert err<1e-10
        values=defaultdict(lambda:np.zeros_like(i4,dtype=complex))
        for y,z,v in outside:
            values[y]+=v@a[idx(z)]
        if m==0 and n==0:
            D=10**11
            ur,ui=(np.rint(z*D).astype(np.int64) for z in (a.real,a.imag))
            mr,mi=(np.rint(z*162).astype(np.int64) for z in (M.real,M.imag))
            assert np.max(np.abs(M-(mr+1j*mi)/162))<1e-14
            assert 2*M.shape[0]*max(int(np.abs(z).max()) for z in (mr,mi))*max(int(np.abs(z).max()) for z in (ur,ui)) < 2**61
            target=np.rint(rhs.real).astype(np.int64)*(D*162)
            er=mr@ur-mi@ui-target
            ei=mr@ui+mi@ur
            e=F(int(np.abs(er).sum()+np.abs(ei).sum()),D*162)
            lower=F(0)
            sums=defaultdict(lambda:(np.zeros((4,4),np.int64),np.zeros((4,4),np.int64)))
            for y,z,v in outside:
                vr,vi=(np.rint(u*2).astype(np.int64) for u in (v.real,v.imag))
                br,bi=sums[y]
                br+=vr@ur[idx(z)]-vi@ui[idx(z)]
                bi+=vr@ui[idx(z)]+vi@ur[idx(z)]
            for br,bi in sums.values():
                lower+=F(isqrt(sum(int(x)**2 for x in br.flat)+sum(int(x)**2 for x in bi.flat)),4*D)
            cert=lower-108*len(outside)*e
            assert cert>F(6,5)
            print("center exact column lower certificate",cert, "float",float(cert))
        rows.append((x,sum(np.linalg.norm(v,ord=2) for v in values.values()),max(np.linalg.norm(v,ord=2) for v in values.values()),err))
    return rows
if __name__=="__main__":
    for m in [0,-1/108,1/108]:
        print("mass",m)
        for row in run(m): print(row)
