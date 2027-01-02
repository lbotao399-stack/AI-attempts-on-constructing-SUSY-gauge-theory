"""Exact two-step test in coordinates with rescaled intermediate field."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, block, ident, kron, mul, pf, scale, tr
from finite import exterior


def main():
    assert 81*320+320==4*(9**4-1)
    # X=sqrt(3) chi_3, Y=3 chi_9. Exponent for past noises is
    # X^T C X/2 + (Y-Q X)^T C (Y-Q X)/6 after mean subtraction.
    c = [[0,1],[-1,0]]
    c3 = kron(c,ident(2))
    q = kron(ident(2),[[Q(3,5),Q(4,5)]])
    p=mul(tr(q),q)
    assert mul(p,p)==p
    h=add(ident(4),scale(p,Q(1,3)))
    hinv=add(ident(4),scale(p,Q(-1,4)))
    assert mul(h,hinv)==ident(4)
    u=scale(tr(q),Q(1,4))
    left=block(mul(c3,h),scale(mul(c3,tr(q)),Q(-1,3)),scale(mul(c,q),Q(-1,3)),scale(c,Q(1,3)))
    trans=block(ident(4),u,scale(q,0),ident(2))
    right=block(mul(c3,h),scale(u,0),scale(q,0),scale(c,Q(1,4)))
    assert mul(tr(trans),left,trans)==right
    assert pf(left)==pf(right)==pf(c3)*pf(c)*Q(1,3)
    assert exterior(left,ident(6))==exterior(right,trans)
    assert Q(1,9)*(1+3)==Q(4,9)
    print("Two successive kernels agree with the direct width-nine square, including all six tags.")


if __name__=='__main__':
    main()

