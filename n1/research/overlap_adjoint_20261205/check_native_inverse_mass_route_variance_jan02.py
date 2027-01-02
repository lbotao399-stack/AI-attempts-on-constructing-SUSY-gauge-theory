"""Independent finite checks of centered-mass contraction, route trace and variance algebra."""
from fractions import Fraction as F
from collections import defaultdict
from math import pi
import numpy as np


def box_weights(L,j):
    w={0:F(1)}
    for _ in range(j):
        out=defaultdict(F)
        for x,a in w.items():
            for k in range(-(L//2),L//2+1):out[x+k]+=a/L
        w=dict(out)
    return w


def main():
    # Actual GW circle eigenvalues, including exact zero and doubler eigenvalues.
    count=0
    for theta in [0., .1, .7, pi/3,pi/2,pi-.001,pi]:
        d=(1+np.exp(1j*theta))/2 if theta not in [0.,pi] else complex(1 if theta==0. else 0)
        for m in [.00001,.01,.2,.8]:
            Dm=d+m*(1-d); K=(1/Dm-1)/(1-m)
            assert -1e-10<=m*K.real<=1+1e-10
            if d==0: assert abs(m*K.real-1)<1e-10
            count+=1
    # Weighted trace of retained actual same-root route rectangle currents:
    # weights L^4*w(z)^2/24^2 and length 2(z2+z3).
    for L in [33,65,129]:
        for j in [1,2,4]:
            w=box_weights(L,j)
            lo=(L+15)//16; hi=L//8
            central=range(lo,hi+1)
            slice_trace={}
            w0=sum(w[x]**2 for x in central)
            wr=sum((w[x]**2*x) for x in central)
            # trace each z1 slice of four-dimensional tensor-product weights.
            for z1 in central:
                slice_trace[z1]= F(L**4,24**2)*w[z1]**2*4*wr*w0*w0
            # Direct 4D sum, independent of factored expression.
            direct=sum(F(L**4,24**2)*(w[a]*w[b]*w[c]*w[d])**2*2*(b+c)
                       for a in central for b in central for c in central for d in central)
            assert direct==sum(slice_trace.values())>0
            # Slice trace uniformly bounded by geometric constants; total scales linearly.
            assert all(t<=F(1,24**2) for t in slice_trace.values())
            assert direct<=F(L,24**2)
    # Matched-weight unitary averaging identity through order two, exact rational.
    skew=[np.array([[0,-1,0],[1,0,0],[0,0,0]],dtype=object),
          np.array([[0,0,0],[0,0,-2],[0,2,0]],dtype=object),
          np.array([[0,0,3],[0,0,0],[-3,0,0]],dtype=object)]
    weights=[F(1,3),F(1,6),F(1,2)];v=np.array([1,2,3],dtype=object)
    V1=sum((w*A@v for w,A in zip(weights,skew)))
    V2=sum((w*(A@A@v)*F(1,2) for w,A in zip(weights,skew)))
    deficit=-(V1@V1+2*v@V2)
    route=F(1,2)*sum(w*wp*((A-B)@v)@((A-B)@v) for w,A in zip(weights,skew) for wp,B in zip(weights,skew))
    assert deficit==route>0
    # Exact GW second-order Schur cancellation with a zero external block.
    rng=np.random.default_rng(303)
    # P on slots 0,1 (one plus-absent, one minus-filled), complement 2,3.
    Gamma=np.diag(np.array([1,-1,1,-1],dtype=object))
    occ=np.diag(np.array([0,1,1,0],dtype=object))
    for _ in range(32):
        A=rng.integers(-5,6,(2,2)).astype(object)
        G=np.block([[np.zeros((2,2),dtype=object),A],[-A.T,np.zeros((2,2),dtype=object)]])
        h=G@occ-occ@G
        D1=Gamma@h; D2=Gamma@(G@h-h@G)*F(1,2)
        assert all(x==0 for x in D1[:2,:2].flat)
        S2=D2[:2,:2]-D1[:2,2:]@D1[2:,:2]
        assert all(x==0 for x in (S2+S2.T).flat)
    print(f'PASS: {count} centered positive-mass eigenvalue tests, 9 exact weighted path-trace factorizations, matched-weight route variance, 32 exact GW zero-block Schur checks.')

if __name__=='__main__':main()
