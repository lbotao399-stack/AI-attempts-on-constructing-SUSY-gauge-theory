"""Check the reflection, parity and residue tests used to determine the trace."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from channels import axes, gamma, chir, c, planes
from matrix import mul, tr, add, scale, ident, det


def check():
    unit=ident(4)
    signed=[mul(c,add(unit,scale(chir,sign))) for sign in (1,-1)]
    reflect=mul(c,gamma[3])
    assert reflect==tr(reflect)==mul(gamma[3],scale(c,-1))
    assert sum(reflect[i][j]**2 for i,j in product((0,1),(2,3)))==2
    for j in axes:
        op=scale(mul(chir,gamma[j]),1j)
        assert det(op)==1 and mul(op,op)==unit
        assert mul(tr(op),c,op)==c
        for a,pair in enumerate(signed):
            assert mul(tr(op),pair,op)==signed[1-a]
        assert mul(tr(op),c,chir,op)==scale(mul(c,chir),-1)
        for k in axes:
            sign=1-2*(k==j)
            assert mul(op,gamma[k],op)==scale(gamma[k],sign)
            assert mul(tr(op),c,gamma[k],chir,op)==scale(mul(c,gamma[k],chir),-sign)
    for i in axes:
        bar=[[z.conjugate() for z in row] for row in gamma[i]]
        assert mul(bar,reflect)==scale(mul(reflect,gamma[i]),1-2*(i==3))
    # The current has the vector sign, including all coefficients of the
    # possible gamma-trace admixture.
    for (i,j),k in product(planes,axes):
        a=mul(gamma[i],gamma[j],gamma[k])
        e=(-1)**((i==3)+(j==3)+(k==3))
        bar=[[z.conjugate() for z in row] for row in a]
        assert mul(bar,reflect)==scale(mul(reflect,a),e)
    for order in range(4,63,2):
        assert all(v%order for v in (2,-2))
        allowed=lambda n: sum(sum(p)%order==0 for p in product((2,-2),repeat=n))
        assert allowed(2)==(4 if order==4 else 2)
        assert allowed(3)==(2 if order==6 else 0)
    # Check the two distinct integrated coefficients without selecting a
    # cyclic character on the other return.
    for weight in (Q(1,9),Q(3,2),Q(22,7)):
        for copies in (1,2,5):
            scalar,energy_a,energy_g=Q(-13,17),Q(3,7),Q(17,19)
            ap=copies*scalar
            periodic=ap-4*weight*copies*energy_a
            folded=ap-4*weight*(copies*energy_a-energy_g)
            assert (ap-periodic)/(4*weight*copies)==energy_a
            assert (folded-periodic)/(4*weight)==energy_g
            assert (folded-ap)/(4*weight)!=energy_g
    s=Q(4,5)
    assert 2-3*s==-2+2*s==Q(-2,5)
    print("4 linear reflections, 24 current entries, 30 charge orders and two subtraction signs passed")


if __name__=="__main__":
    check()
