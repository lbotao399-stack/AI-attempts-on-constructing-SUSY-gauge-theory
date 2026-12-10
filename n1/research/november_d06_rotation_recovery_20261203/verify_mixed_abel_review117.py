#!/usr/bin/env python3
"""Independent exact audit of mixed interval-Abel / combined-spin weighting.

Finite rational electric model weights, NOT actual Wilson Bessel or thermal
data. Matrices couple multiple joint spin labels and a finite inner fiber.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict

rng=Random(117092)


def norm2(x):
    return sum(v*v for v in x)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def apply(A,x):
    return [sum(v*x[j] for j,v in row.items()) for row in A]


def adjoint(A):
    out=[{} for _ in A]
    for i,row in enumerate(A):
        for j,v in row.items():
            out[j][i]=v
    return out


def norm_bound(A):
    r=max(sum(abs(v) for v in row.values()) for row in A)
    c=max(sum(abs(v) for v in row.values()) for row in adjoint(A))
    return max(F(1),r,c)


def make(d,labels):
    # Labels use integer twice-spin coordinates plus a 2-dimensional fiber.
    A=[]
    coupled=0
    for i,lab in enumerate(labels):
        avail=[j for j,l2 in enumerate(labels)
            if all(abs(a-b)<=2*w for a,b,w in zip(lab,l2,d))]
        js=rng.sample(avail,min(7,len(avail)))
        row={j:F(rng.choice((-3,-2,-1,1,2,3)),6) for j in js}
        for j in js:
            coupled+=sum(x!=y for x,y in zip(lab,labels[j]))>=2
        A.append(row)
    return A,coupled


def pexp(vals):
    out=F(1)
    for v in vals:
        out*=v
    return out


def inputvec(labels,seed):
    # Nonsparse, deterministic rational coordinates, not a single-spin vector.
    return [F(((i+seed)*(i+2*seed+3))%23-11,17) for i,_ in enumerate(labels)]


def permute_mixed(A,x,roots,sgn):
    pre=[z*(r**(-sgn)) for z,r in zip(x,roots)]
    return [z*(r**sgn) for z,r in zip(apply(A,pre),roots)]


def sequential(ops,signs,x,roots):
    for A,sgn in reversed(tuple(zip(ops,signs))):
        x=permute_mixed(A,x,roots,sgn)
    return x


def interval_layer_count():
    # Truncate the monotone v extension at a finite point; telescoping
    # expansion then exact. Explicitly include formerly empty l>m intervals.
    checks=empty=0
    for d,j in product(range(4),range(9)):
        # integer doubled-spin grid; enlargement shift is 2d.
        shift=2*d
        L=j+shift+2
        M=j+shift+3
        def u(n):return F((n+1)*(n+3),5)
        def v(n):return F(1,3**n) if n<=M else F(0)
        du=lambda l:u(l)-(u(l-1) if l else 0)
        dv=lambda m:v(m)-v(m+1)
        tot=F(0)
        for l in range(L+1):
            for m in range(M+1):
                if max(0,l-shift)<=j<=m+shift:
                    z=du(l)*dv(m);tot+=z
                    if l>m and z:
                        empty+=1
        assert tot==u(j+shift)*v(max(0,j-shift))
        checks+=1
    assert empty>0
    return checks,empty


def joint_fixture(shape,ds):
    labels=tuple(t for t in product(*(range(n) for n in shape)) for _ in range(2))
    axes=len(shape)
    ops=[]
    coupled=0
    for d in ds:
        A,c=make(d,labels);ops.append(A);coupled+=c
    bounds=[norm_bound(A) for A in ops]
    # A genuine coupled operator need not factor by links/fiber.
    assert coupled
    checks=rects=0
    for seed in range(1,4):
        x=inputvec(labels,seed)
        for A,L,d in zip(ops,bounds,ds):
            y=apply(A,x)
            # Non-geometric u and v to test the nonmonotone product, not
            # merely another pure monotone exponential.
            def u(e,n):return F((n+1)*(n+3+e),e+2)
            def v(e,n):return F(1,(n+2+e)**3)
            def wf(j,shift):
                return pexp(u(e,j[e]+2*shift[e])*v(e,max(0,j[e]-2*shift[e]))
                            for e in range(axes))
            lhs=sum(wf(j,[0]*axes)*z*z for j,z in zip(labels,y))
            rhs=L*L*sum(wf(j,d)*z*z for j,z in zip(labels,x))
            assert lhs<=rhs
            checks+=1
            # Explicit mixed interval projection identity before any
            # compression or physical-state restriction.
            for _ in range(9):
                l=[rng.randrange(n+2) for n in shape]
                m=[rng.randrange(n+2) for n in shape]
                out=[all(a<=v<=b for a,v,b in zip(l,j,m)) for j in labels]
                ext=[all(max(0,a-2*w)<=v<=b+2*w for a,v,b,w in zip(l,j,m,d))
                     for j in labels]
                for i,row in enumerate(A):
                    if out[i]:
                        assert all(ext[k] for k in row)
                pre=[z if flag else F(0) for z,flag in zip(x,ext)]
                after=apply(A,pre)
                assert all(not flag or a==b for a,b,flag in zip(y,after,out))
                assert sum(z*z for z,flag in zip(y,out) if flag)<=L*L*norm2(pre)
                rects+=1
    # Half-integer j = n/2. Choose k_j = r^(-2j²-3j), a rational
    # square since r=(3/2)^2 etc and exponent n(n+3)/2 is integer.
    rs=[F(3+e,2)**2 for e in range(axes)]
    def kroot(j):
        return pexp(F(2,3+e)**(n*(n+3)//2) for e,n in enumerate(j))
    roots=[kroot(j) for j in labels]
    ratios=0
    for e,n,d in product(range(axes),range(10),range(5)):
        v=lambda n:rs[e]**(-n*(n+3)//2)
        # n*(n+3) always even; n+2d corresponds to spin j+d.
        env=rs[e]**(2*n*d+2*d*d+3*d)
        assert v(n)/v(n+2*d)==env
        assert v(max(0,n-2*d))/v(n)<=env
        ratios+=2
    mix=adj=therm=0
    stateweights=[F(1,6),F(1,3),F(1,2)]
    states=[inputvec(labels,s) for s in (2,4,7)]
    for m in range(1,len(ops)+1):
        D=[sum(d[e] for d in ds[:m]) for e in range(axes)]
        L=pexp(bounds[:m])
        def R(j):
            return pexp(rs[e]**(2*j[e]*D[e]+2*D[e]**2+3*D[e]) for e in range(axes))
        right=[L*L*sum(R(j)*z*z for j,z in zip(labels,x)) for x in states]
        reverse=[adjoint(A) for A in reversed(ops[:m])]
        for signs in product((-1,1),repeat=m):
            vals=[sequential(ops[:m],signs,x,roots) for x in states]
            vals_adj=[sequential(reverse,tuple(-s for s in reversed(signs)),x,roots) for x in states]
            for v,w,rr in zip(vals,vals_adj,right):
                assert norm2(v)<=rr
                assert norm2(w)<=rr
                mix+=2
            assert dot(vals[0],states[1])==dot(states[0],vals_adj[1])
            adj+=1
            assert sum(p*norm2(v) for p,v in zip(stateweights,vals)) <= sum(p*r for p,r in zip(stateweights,right))
            therm+=1
    return checks,rects,ratios,mix,adj,therm,coupled


def shell_constants():
    checks=0
    for n,d,D in product(range(11),range(7),range(10)):
        assert (2*(n+2*d)*D+2*D*D+3*D+2*n*d+2*d*d+3*d)==2*n*(D+d)+2*(D+d)**2+3*(D+d)
        checks+=1
    q=F(18,125)
    rf=(5*q)**4/(25*(1-5*q))
    assert 13*rf<1
    assert F(22,10)*F(11,10)<F(5,2)
    assert F(11,10)/4 < F(28,100)
    # Independent rational character constants in the large-visit branch.
    assert F(2,1)*F(28,100)/F(95,100)<F(6,10)
    assert 1+F(52,100)*F(1,2)*(F(2)/F(95,100))**2<F(22,10)
    return checks


def main():
    lc,empty=interval_layer_count()
    fixtures=(
        joint_fixture((4,3),((1,0),(1,1),(0,1),(1,1))),
        joint_fixture((3,3,3),((1,1,0),(1,0,1),(0,1,1))),
        joint_fixture((3,5),((0,1),(1,1),(1,0))),
    )
    sums=tuple(sum(xs) for xs in zip(*fixtures))
    ec=shell_constants()
    print("PASS independent mixed Abel:",lc,"interval reconstructions,",empty,
          "new formerly-empty interval contributions;",sums[0],"joint weighted norm checks,",sums[1],
          "projector rectangle checks,",sums[2],"half-grid ratio envelope checks,",sums[3],
          "all-sign joint mixed/adjoint norms,",sums[4],"literal reversed adjoint pair checks,",sums[5],
          "positive weighted-state norm checks,",sums[6],"nonseparable multi-link matrix entries;",
          ec,"combined-degree exponent checks and exact NB/character constants.")

if __name__=="__main__":
    main()
