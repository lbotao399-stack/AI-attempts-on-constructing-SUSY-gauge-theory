# Color reduction of the Majorana cubic Wick sum

Use the conventions and direct endpoint expansion in
[one_loop_inventory.md](one_loop_inventory.md). Let E1=D0 O1+D1 O0,
with two gauge legs and one gluino leg. Let Y0 contain one curvature
leg and one gluino leg. In SU(2), every invariant three-adjoint
tensor is a multiple of epsilon. Thus E1 has the form

    E1 = (1/2) sum epsilon_{abc} K(I,J;R) A_I^a A_J^b psi_R^c,
    K(I,J;R) = -K(J,I;R),

where I,J collect the gauge space and polarization labels and R
collects the gluino site and spin label. The symmetry follows from
defining the vertex by two gauge derivatives at zero field. A
contracted internal pair of its gauge legs is identically zero for
a color-diagonal covariance, even if the gauge kernel is not diagonal
in geometry or polarization.

Use an adjoint color generator (ad T^d)_{cs}=epsilon_{dsc} and label
the fermion row c at E1 and s at Y0. With the minus sign and the
Majorana ordering already included in the kinematic kernel
-Omega F1(A) Omega, the three gauge Wick pairings reduce as follows.

* Gluon from F1 paired with the gluon of Y0: the remaining two
  E1 gauge legs pair internally, so this term is zero.
* Gluon from F1 paired with the first E1 gauge slot and the second
  E1 slot paired with Y0: color sum is
  sum_{abc} epsilon_{abc} epsilon_{abc}=6.
* Gluon from F1 paired with the second E1 gauge slot instead:
  color sum is -6, and the kinematic kernel also changes sign after
  relabeling the E1 gauge slots. The two full terms are therefore
  equal, canceling the factor of 1/2 in the vertex definition.

This reduction is independent of the spin/momentum Wilson kernel.
If the chosen implementation transposes the adjoint generator its
minus sign must be accounted for before using the color factor.
The two free Majorana covariances belong on the two opposite sides
of F1; the color reduction does not permit collapsing their order
or treating the gauge attachment as a scalar tadpole.

The same antisymmetry removes the within-E1 pairing in E1 Y1.
The two cross pairings are equal after relabeling the slots and
carrying their corresponding color signs. These statements prune
contractions; the surviving momentum sum and continuum matching
remain open.

## Exact color replay

```python
from itertools import product
def e(a,b,c):
    return ((b-a)*(c-a)*(c-b))//2
r = list(product(range(3), repeat=3))
assert [sum(e(a,b,c)*e(a,b,c) for a,b,c in r),
        sum(e(a,b,c)*e(b,a,c) for a,b,c in r)] == [6,-6]
assert all(sum(e(a,a,c) for a in range(3)) == 0 for c in range(3))
```
