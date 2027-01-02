"""Exact finite weighted affine/column-window/score/ratio identities."""
from random import Random
import sympy as s
rng=Random(2207)
for _ in range(50):
    n=rng.randrange(2,6); m=n+2
    # first n rows identity guarantees full rank throughout
    L=s.eye(n).col_join(s.Matrix(2,n,[s.Rational(rng.randrange(-4,5),7) for i in range(2*n)]))
    f=s.Matrix(m,1,[s.Rational(rng.randrange(-4,5),8) for i in range(m)])
    W=s.diag(*[s.Rational(rng.randrange(1,8),8) for i in range(m)])
    tau=s.Rational(rng.randrange(1,4),8)
    A=L.T*(s.eye(m)-tau*W)*L; dA=-L.T*W*L
    j=L.T*(s.eye(m)-tau*W)*f; dj=-L.T*W*f
    x=s.Matrix(n,1,[s.Rational(rng.randrange(-3,4),6) for i in range(n)])
    raw=L*x+f
    assert (raw.T*raw-tau*raw.T*W*raw)[0] == (raw.T*(s.eye(m)-tau*W)*raw)[0]
    Rt=s.zeros(n); dRt=s.zeros(n)
    for e in range(n):
        O=sorted({e,*[i for i in range(n) if rng.randrange(2)]})
        R=A.extract(O,O).inv()
        dR=-R*dA.extract(O,O)*R
        a=-R*j.extract(O,[0])
        da=-dR*j.extract(O,[0])-R*dj.extract(O,[0])
        Lp=L[:,O]
        assert da==R*Lp.T*W*(Lp*a+f)
        for ii,i in enumerate(O):
            Rt[i,e]=R[ii,O.index(e)]
            dRt[i,e]=dR[ii,O.index(e)]
        Ecol=A*Rt[:,e]-s.eye(n)[:,e]
        dEcol=dA*Rt[:,e]+A*dRt[:,e]
        assert all(Ecol[i]==0 and dEcol[i]==0 for i in O)
    C=(Rt+Rt.T)/2; dC=(dRt+dRt.T)/2
    mu=-Rt.T*j; dmu=-dRt.T*j-Rt.T*dj
    E=A*Rt-s.eye(n); ell=A*mu+j
    assert ell==-A*E.T*A.inv()*j
    # Some synthetic arbitrary windows need not yield positive symmetrized C;
    # choose only PD cases for the normalized score trace test.
    if all(C[:i,:i].det()>0 for i in range(1,n+1)):
        Ci=C.inv()
        assert s.trace(Ci*dC*Ci*C)-s.trace(Ci*dC)==0
        y=x-mu
        assert (-(L*x+f).T*(s.eye(m)-tau*W)*(L*x+f))[0]/2 == -( (L*mu+f).T*(s.eye(m)-tau*W)*(L*mu+f))[0]/2-(ell.T*y)[0]-(y.T*A*y)[0]/2
print('PASS 50 exact weighted affine, own-window interior defect and normalized score trace cases')
