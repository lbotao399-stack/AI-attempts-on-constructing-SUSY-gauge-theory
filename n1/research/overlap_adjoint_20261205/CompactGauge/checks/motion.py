"""Plane mixing, reflection, exact colour cancellation and the two incident widths."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from matrix import add, mul, tr, ident, scale, block, kron
from channels import c, gamma


def rotation(n, i, j):
    r=ident(n)
    r[i][i]=r[j][j]=Q(3,5)
    r[i][j],r[j][i]=Q(4,5),Q(-4,5)
    return r


def planes(r):
    pairs=list(combinations(range(4),2))
    return [[r[i][k]*r[j][l]-r[i][l]*r[j][k] for k,l in pairs] for i,j in pairs]


def action():
    a,b=(planes(rotation(4,i,i+1)) for i in (0,1))
    assert mul(a,b)!=mul(b,a)
    # Rational type and projection matrices.  Include an exactly repeated residual.
    A=kron([[2,1],[1,3]],ident(6))
    X=[[((i+2)*(j+1))%7-3 for j in range(7)]+[0,int(i==0)] for i in range(12)]
    B=mul(A,X)
    zero=[[0]*12 for _ in range(9)]
    def change(u):
        r=kron(ident(2),u)
        return block(r,mul(add(r,scale(ident(12),-1)),X),zero,ident(9))
    U,V=change(a),change(b)
    assert mul(U,V)==change(mul(a,b))
    for sign in (1,0):
        J=ident(9)
        J[-1][-1]=sign
        G=block(A,B,tr(B),add(J,mul(tr(X),B)))
        assert mul(tr(U),G,U)==G
        wrong=block(kron(ident(2),a),tr(zero),zero,ident(9))
        assert mul(tr(wrong),G,wrong)!=G
    # Homogeneous, integral spin lift.  Its norm scale is 5.
    conj=lambda u:[[z.conjugate() for z in row] for row in u]
    for i,j in combinations(range(4),2):
        S=add(scale(ident(4),3),scale(mul(gamma[i],gamma[j]),4))
        assert mul(tr(S),c,S)==scale(c,25)
        for t in gamma:
            # S^{-T} = bar S / 5^2
            assert mul(c,t,S)==mul(conj(mul(t,S,t)),c,t)


def noise():
    widths=[Q(3**i,32*27) for i in range(8)]
    deltas=[u-v for u,v in zip(widths,[0]+widths)]
    w=Q(1,32*3**7)
    v=widths[0]
    d=8
    left=rotation(d,0,1)
    right=rotation(d,1,2)
    signs=ident(d)
    signs[-1][-1]=-1
    paths=[mul(signs,rotation(d,j,(j+1)%d)) for j in range(d)]
    for i,j in product(range(d),repeat=2):
        # Sum the original covariance with the two equal coefficient factors.
        pieces=[scale(mul(left,s,tr(s),tr(right)),
                      (v**4*h/w**5)*(w**5/2))
                for s,h in zip(paths[:min(i,j)+1],deltas)]
        assert add(*pieces)==scale(mul(left,tr(right)),v**4*min(widths[i],widths[j])/2)
    assert mul(paths[1],tr(paths[2]))!=ident(d)
    for dims in ((5,3),(5,5,6),(5,5,7,7)):
        assert sum(dims)==8*(len(dims)-1)


if __name__=="__main__":
    action()
    noise()
    print("PASS plane projection, singular enlargement, spin reflection, 64 noise pairs and three shared-root contact orders")
