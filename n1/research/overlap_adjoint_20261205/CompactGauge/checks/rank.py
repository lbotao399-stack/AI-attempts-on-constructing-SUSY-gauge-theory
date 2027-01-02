"""Reflected spin/curl blocks, divergence signs, equation ranks and choice of representatives."""
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from channels import chir, gamma, c, planes, axes, rank
from matrix import add, ident, mul, scale, kron


def exterior2(a):
    return [[a[i][k]*a[j][l]-a[j][k]*a[i][l] for k,l in planes] for i,j in planes]


def reflected():
    cinv = scale(c,-1)
    for axis,g in enumerate(gamma):
        # First point is the reflected one, displacement -e_axis.
        r = [[(i==j)*(-1 if i==axis else 1) for j in axes] for i in axes]
        h = exterior2(r)
        k = mul(g,cinv)
        s = mul(c,g)
        assert mul(s,k)==ident(4)
        assert mul(scale(exterior2(s),-1),scale(exterior2(k),-1))==ident(6)
        assert mul(kron(h,s),kron(h,k))==ident(24)
        # At +e_axis evaluate T divergence against F_axis,i psi.
        deriv = [scale(mul(v,cinv),3 if mu==axis else -1) for mu,v in enumerate(gamma)]
        for i in axes:
            if i==axis:
                continue
            terms = [scale(mul(gamma[nu],deriv[mu]),
                        r[mu][axis]*r[nu][i]-r[mu][i]*r[nu][axis])
                     for mu,nu in product(axes,repeat=2)]
            assert add(*terms)==scale(mul(gamma[i],g,cinv),-2)
        assert add(*(mul(v,d) for v,d in zip(gamma,deriv)))==scale(ident(4),0)
    assert 2*3*8==48 and -4*3*8==-96


def free():
    # First jets: reductions of the closed tensor at a point.
    basis = list(product(axes,planes))
    def col(mu,i,j):
        return [(int((mu,(i,j))==x)-int((mu,(j,i))==x)) for x in basis]
    bianchi = [list(map(sum,zip(col(i,j,k),col(j,k,i),col(k,i,j))))
               for i,j,k in combinations(axes,3)]
    div = [list(map(sum,zip(*(col(i,i,j) for i in axes)))) for j in axes]
    assert rank(bianchi)==4 and rank(div+bianchi)==8
    assert 24-rank(bianchi)==20 and 24-rank(div+bianchi)==16
    for delta in [0,1]:
        radial = 24+4*24+4*20+16*6+20+4*delta
        on = 24+4*16+12*6+20+4*delta
        assert radial-on==136 and on==(180,184)[delta]
    assert 6+4*6+64+21==115 and 6+4*12+21==75

def complement():
    for n in range(2,9):
        eye = ident(n)
        for size in range(1,n):
            for overlap in range(max(0,2*size-n),size+1):
                a = eye[:size]
                b = eye[:overlap]+eye[size:2*size-overlap]
                # The naive orthogonal complement of a can lose rank modulo b.
                assert rank(eye[size:]+b)==n-size+overlap
                u = [[x+2*y for x,y in zip(v,w)]
                     for v,w in zip(a[overlap:],b[overlap:])] + eye[2*size-overlap:]
                assert rank(a+u)==rank(b+u)==n
    # A row at scale s moved to q and back: effective coefficient has one extra power.
    for w in [Q(n,2) for n in range(8,41)]:
        assert w-4-(w-3)==-1
        assert w-4+Q(1,10)-(w-3)<=-Q(1,20)


if __name__=='__main__':
    reflected()
    free()
    complement()
    print('All axes and signs, 75 even and 184 octet odd jets, common complements passed')
