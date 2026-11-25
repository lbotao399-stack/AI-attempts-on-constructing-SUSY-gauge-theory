# Exact finite-box crossed double-commutator fixture

This is one bare subfamily in [the endpoint inventory](one_loop_inventory.md),
not the full endpoint coefficient and not a matched Q1. Reproduce with
`node crossed_d2_replay.js`.

Use a 4^3 x 6 thermal box with the periodic gauge zero mode omitted
and covariance delta_(mu,nu) delta_(a,b)/khat². Fields on links use
site-origin Fourier phases. Take the split endpoints at +/-e2,
with spectator F13(-q) and e00^T psi(-p), and parameter xi=e00.
External momenta in units of pi/2 are p=(1,0,0,1), q=(1,0,0,0);
r=(-1,0,1,-1) or (0,0,1,-1). Set k=p+r and h=k+q.
For spin/charge conventions use [the chiral tree fixture](chiral_tree_control.md).

In D2 O0 Y0 the same-link internal contraction cancels in this
gauge, as already shown. Of the two crossed connections, the ordering
with the summed curvature generator on the outside gives zero by
invariance of the trace pairing; the other gives 2 delta_(c,d)
after the internal color sum. Multiplying by 1/24 from the logarithmic
tangent leaves 1/12 per color. The spectator curvature selects A3
with factor -i/2. The ordered spin contraction for gamma3 is -1/6
and the sum of endpoint phases in its tangent is 1+i. Together the
prefactor for the convolution is (-1+i)/144.

The linear improved b row on A3, with the link phase measured
from the base site, is

    B3(l)=(i/2)(1+exp(-i l3)) cos²(l4/2)
          [sin(l1) cos²(l2/2) + i sin(l2) cos²(l1/2)].

Sum the two placements of the varied endpoint. The internal line
contributes exp(i l·(y-z)), the external phase at the varied link
z is exp(i h·z), and the stencils give B3(l) and B3(h-l).
Since h2=0, exchanging x,y produces the factor 2 cos(2 l2).
Thus

    S(h)=(1/V) sum_(l != 0) [2 cos(2 l2) B3(l) B3(h-l)]/lhat².

In the loop sum the temporal spacing is pi/3, not the pi/2
unit used in listing the external momenta above. Both h have
zero temporal component. There are 383 nonzero periodic modes.
For h=(1,0,1,0), S=1403(1-i)/241920 and its contribution is
1403 i/17418240 per color. For h=(2,0,1,0), S=-11(1-i)/3780
and its contribution is -11 i/272160 per color. This strips
only common external Fourier-volume factors. Both coefficients
were independently replayed with exact integers. They are not
gauge-independent and can cancel against other diagram families.

Next compare this regression against the general path evaluator
with Gaussian contractions, then add the other path and cubic
terms and perform the composite matching independently.
