#!/usr/bin/env python3
"""Independent exact sign and contact replay for original mixed gauge sheet.

The rational quaternion checks use actual SU(2) words and derivatives. Finite
circulant/Fock fixtures test the transfer composition, not Wilson dynamics.
"""
from fractions import Fraction as F
from itertools import product
from math import prod


def qmul(a,b):
    w,x,y,z=a
    u,v,s,t=b
    return (w*u-x*v-y*s-z*t,
            w*v+x*u+y*t-z*s,
            w*s-x*t+y*u+z*v,
            w*t+x*s-y*v+z*u)


def qconj(a):
    return (a[0],-a[1],-a[2],-a[3])


def q(v):
    s=sum(x*x for x in v)
    return (F(1-s,1+s),*(F(2*x,1+s) for x in v))


ONE=(F(1),F(0),F(0),F(0))
GEN=tuple(tuple(F(int(i==a+1),2) for i in range(4)) for a in range(3))


def qprod(*xs):
    out=ONE
    for x in xs:
        out=qmul(out,x)
    return out


def quaternion_checks():
    samples=[q(v) for v in ((0,0,0),(1,0,0),(1,2,0),(1,-1,2),
                            (2,1,-1),(-2,0,3),(1,1,1))]
    faces=frames=0
    beta=F(11,3)
    for g,h in product(samples,repeat=2):
        # Four actual adjacent oriented clover words, with time links 1.
        out_future=qprod(ONE,h,ONE,qconj(g))
        out_past=qprod(h,ONE,qconj(g),ONE)
        in_past=qprod(ONE,qconj(g),ONE,h)
        in_future=qprod(qconj(g),ONE,h,ONE)
        assert out_future==out_past==qmul(h,qconj(g))
        assert in_past==in_future==qmul(qconj(g),h)
        for a,T in enumerate(GEN):
            # In the anti-Hermitian basis T_a=imaginary unit a/2,
            # Tr(T_a U)=2 scalar(T_a U).
            for U,der in ((out_future,qprod(T,h,qconj(g))),
                          (out_past,qprod(T,h,qconj(g))),
                          (in_past,qprod(h,T,qconj(g))),
                          (in_future,qprod(h,T,qconj(g)))):
                trTU=2*qmul(T,U)[0]
                literal=-trTU/2
                dlog=beta*der[0]
                assert literal==-dlog/beta
                assert literal==U[a+1]/2
                faces+=1
        # Actual rooted based plaquette gauge transform conjugation and
        # color contraction against a spatial rooted curvature quaternion.
        for frame in samples[:4]:
            U=out_future; V=in_future
            U1=qprod(frame,U,qconj(frame)); V1=qprod(frame,V,qconj(frame))
            assert sum(U[a]*V[a] for a in (1,2,3))==sum(U1[a]*V1[a] for a in (1,2,3))
            frames+=1
    return faces,frames


def mat(rows):
    return tuple(tuple(F(x) for x in row) for row in rows)

def diag(xs):
    return tuple(tuple(F(xs[i]) if i==j else F(0) for j in range(len(xs))) for i in range(len(xs)))

def tr(A):
    return tuple(zip(*A))

def scale(A,t):
    return tuple(tuple(t*x for x in row) for row in A)

def add(A,B):
    return tuple(tuple(x+y for x,y in zip(ar,br)) for ar,br in zip(A,B))

def sub(A,B):
    return add(A,scale(B,F(-1)))

def mm(A,B):
    bt=tr(B)
    # A sparse row dot product is enough for the 18 x 18 fixtures.
    return tuple(tuple(sum(x*y for x,y in zip(a,b) if x and y) for b in bt) for a in A)

def mp(*xs):
    out=xs[0]
    for A in xs[1:]:
        out=mm(out,A)
    return out

def comm(A,B):
    return sub(mm(A,B),mm(B,A))

def kr(A,B):
    return tuple(tuple(A[i][j]*B[a][b]
        for j in range(len(A[0])) for b in range(len(B[0])))
        for i in range(len(A)) for a in range(len(B)))

def inv2(A):
    d=A[0][0]*A[1][1]-A[0][1]*A[1][0]
    return ((A[1][1]/d,-A[0][1]/d),(-A[1][0]/d,A[0][0]/d))

def blocks(B):
    n=len(B); m=len(B[0])
    return tuple(tuple(B[i//m][i%m][j%m] if i//m==j//m else F(0)
                       for j in range(n*m)) for i in range(n*m))

def sum_mats(xs):
    out=xs[0]
    for A in xs[1:]: out=add(out,A)
    return out


def matrix_checks():
    K0=mat(((3,1,1),(1,3,1),(1,1,3)))
    D0=mat(((0,1,-1),(-1,0,1),(1,-1,0)))
    I=diag((1,1,1)); I2=diag((1,1))
    Kg=kr(K0,K0); Dxg=kr(D0,I); Dyg=kr(I,D0)
    assert mm(Kg,Dxg)==mm(Dxg,Kg) and mm(Kg,Dyg)==mm(Dyg,Kg)
    assert tr(Dxg)==scale(Dxg,F(-1))
    Xg=mm(Kg,Dxg); Yg=mm(Kg,Dyg)
    # Exact shared-cut product of the two genuine one-derivative ratios.
    shared=tuple(tuple(Xg[i][j]*Yg[i][j]/Kg[i][j] for j in range(9)) for i in range(9))
    overlap=tuple(tuple(Xg[i][j]**2/Kg[i][j] for j in range(9)) for i in range(9))
    assert shared==mp(Kg,Dxg,Dyg)
    assert overlap!=mp(Kg,Dxg,Dxg)
    K=kr(Kg,I2); Dx=kr(Dxg,I2); Dy=kr(Dyg,I2)
    X=kr(Xg,I2); Y=kr(Yg,I2); Z=kr(shared,I2)
    Mx=kr(diag(tuple(F(1+x,2) for x in range(3) for y in range(3))),I2)
    My=kr(diag(tuple(F(2-y,3) for x in range(3) for y in range(3))),I2)
    Vx=mm(Dx,Mx); Vy=mm(Dy,My)
    assert Vx!=mm(Mx,Dx) and Vy!=mm(My,Dy)
    assert comm(Vx,Vy)==scale(Vx,F(0))
    assert comm(tr(Vx),tr(Vy))==scale(Vx,F(0))
    # Pointwise (gauge-diagonal), nonlinear Fock Cholesky factors depending
    # on BOTH coordinates make the true relative contact nontrivial.
    def Jmake(seed):
        return [mat(((F(2+x+seed,2),0),
                     (F((x+1)*(y+1)+seed,5),F(2+y+seed,3))))
                for x in range(3) for y in range(3)]
    ncases=contacts=nonzero=0
    for s in range(2):
        Js=Jmake(s)
        J=blocks(Js); Ji=blocks([inv2(B) for B in Js])
        C=mm(J,tr(J))
        # C commutes with the pure gauge multipliers but not V derivatives.
        assert mm(C,Mx)==mm(Mx,C) and mm(C,My)==mm(My,C)
        Lx=sub(mm(Vx,C),mm(C,tr(Vx)))
        Ly=sub(mm(Vy,C),mm(C,tr(Vy)))
        assert tr(Lx)==scale(Lx,F(-1)) and tr(Ly)==scale(Ly,F(-1))
        # Literal one-source product of earlier and later-cut marked K.
        assert mm(mm(K,Lx),K)==add(mp(X,Mx,C,K),mp(K,Mx,C,X))
        assert mm(mm(K,Ly),K)==add(mp(Y,My,C,K),mp(K,My,C,Y))
        # The complete same-clock original unrotated joint product.
        actual=sum_mats([mp(Z,Mx,My,C,K),mp(X,Mx,My,C,Y),
                         mp(Y,Mx,My,C,X),mp(K,Mx,My,C,Z)])
        central=sum_mats([mp(Vx,Vy,C),scale(mp(Vx,C,tr(Vy)),F(-1)),
                          scale(mp(Vy,C,tr(Vx)),F(-1)),mp(C,tr(Vy),tr(Vx))])
        assert actual==mp(K,central,K)
        ax=mp(Ji,Vx,J); ay=mp(Ji,Vy,J)
        hx=sub(ax,tr(ax)); hy=sub(ay,tr(ay))
        axy=mp(Ji,central,tr(Ji))
        defect=sub(axy,mm(hx,hy))
        assert defect==scale(comm(ay,tr(ax)),F(-1))
        nonzero += any(any(row) for row in defect)
        contacts+=1
        for t in range(2):
            J1=blocks(Jmake(t+2)); C1=mm(J1,tr(J1))
            Ly1=sub(mm(Vy,C1),mm(C1,tr(Vy)))
            actual=sum_mats([mp(X,Mx,C,Y,My,C1,K),
                             mp(X,Mx,C,K,My,C1,Y),
                             mp(K,Mx,C,Z,My,C1,K),
                             mp(K,Mx,C,X,My,C1,Y)])
            assert actual==mp(K,Lx,K,Ly1,K)
            assert mm(C1,My)==mm(My,C1)
            ncases+=1
    assert nonzero>0
    return ncases,contacts,nonzero,81,1


def spectral_checks():
    count=0
    # Rational b entries real, sufficient as independent sign/ratio control.
    # Choose q=s^2 so square roots of eigenline bridge also exact.
    for s,N,z,b1,b2 in product((F(1,9),F(2,3),F(7,8)),(2,6,20),
                                (F(1,2),F(2),F(4)),(F(-2),F(1,3)),(F(-1),F(3,2))):
        q=s*s; a1=s*b1; a2=b2/s
        # normalized weight common λ_i^N/Z omitted; second orientation q^N.
        diff=(1-q**N)*((b1*b1-b2*b2)-(a1*a1-a2*a2))
        price=(1-q**N)*(1-q)*(b1*b1+b2*b2/q)
        assert diff==price and price>=0
        h=a1+a2
        assert h*h<=2*(q*b1*b1+b2*b2/q)
        arc=(1-q**N)*(1-q*q)/((1-q)**2+q*z)
        # z>=1/2 gives denominator≥1/4 and (1+q)≤2, so ≤8.
        assert arc*h*h<=16*price
        count+=1
    return count


def main():
    f,g=quaternion_checks()
    a,c,n,shared,over=matrix_checks()
    s=spectral_checks()
    print("PASS independent mixed gauge:",f,"actual clover first ratio signs;",g,
          "rooted color gauge frames;",shared,"disjoint shared-kernel entries,",over,
          "repeated-link contact veto;",a,"adjacent full source words;",c,
          "same-clock joints (",n,"nonzero relative commutators);",s,"positive hard pair comparisons.")

if __name__=="__main__":
    main()
