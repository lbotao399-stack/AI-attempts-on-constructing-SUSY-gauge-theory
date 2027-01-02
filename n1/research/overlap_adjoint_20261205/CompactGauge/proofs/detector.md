# Three measurements on the open simple sector

## A lower bound before taking the bra

Use the five coordinates of [the microscopic projection](microscopic.md)
on the reference, at plus output and charge $-1$. Work throughout on
one simple ideal. Use the ordinary physical lifts of [the columns](columns.md),
in $a_s$ units as in [the change of units](equations.md).
At the bottom use the readings themselves as coordinates, absorbing
the inverse unit triangular matrix there and the fixed volume
conversion. Write $\mathcal B_N(z;f)$ for the resulting bare singleton
transported from $z$ at zero. Use the same stencils for the lower
fields. There is no odd number term. This use of the ordinary
physical lifts applies also on diagonal products. A change from
the five starting stencils to these lifts in this calculation
requires recomputing the effective projections with them.

Write $C$ for the subspace $x_1=x_2=0$. There is a finite family
of smooth spin profiles $f_l$ at fixed period $D_0$ such that
$$
 m|z|\le\|Tz\|,\qquad
 Tz=\big(\nu_{0,N}(\mathcal B_N(z;f_l))\big)_l,\qquad z\in C,
 \quad m>0.                                                       \tag{1}
$$
Here $\nu$ is [the retained state](retained_spin.md), and the
norm adds the variations, with all exterior coordinates and
the instruction variables retained. The constants in (1)
may depend on $D_0$, uniformly on its cutoff tail. We give
the actual tests, refining [the octet argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/detector.md).

Restrict the terminal links to a ball about identity with no
failed tests. Remove the scalar in [the terminal formula](fit.md)
and undo the bounded change to the occupied graph. Both directions
of these changes are bounded at fixed $D_0$. For the scalar
use also the two bounds on $e^{-u_0}\mathcal Z$ in
[the normalization](vacuum.md). In graph coordinates use
the splitting into the occupied graph and the space of
particle directions. An occupied covector for a hole vanishes
on the latter. Thus a monomial has its indicated numbers of
holes and particles in this splitting. The remaining unmarked
exponential has constant one and all positive terms have
degree at least two. Taking one excitation consequently
reads precisely the projected one-slot coefficient of
the increment. One can integrate out unused instructions
at this stage by contraction of variation. No lower bound
on a Pfaffian at a prescribed link field is needed.

For unit $z$ the resulting functions in a smooth local
frame have two bounded derivatives by [the step](step.md),
the column estimate and the spectral interval of the smooth
projection. At identity their value is zero since a simple Lie
algebra has no invariant vector in its adjoint. Consequently
a derivative of the frame contributes zero there.

Use cell momenta $p,k$ with $p$ periodic and $k$ antiperiodic
in each direction. Vary the links by the unit-edge integrals
of $t_0 A\exp(ip\cdot x)$ with one unit color, $A$ a polarization.
Test the slot against the projected $h_0\xi\exp(ik\cdot x)$
with the same color and negative chirality at zero momentum.
The profile $f$ uses $-p-k$ in these units. After division by
the number of terminal sites all roots give the same answer.
Write $B_{\mu\nu}=i(p_\mu A_\nu-p_\nu A_\mu)$ and
$\gamma(B)$ for the increasing-plane Clifford sum in
[the current definition](ward.md). Through quadratic order,
with the Euclidean axis metric, the first derivative on $C$ is
$$
 -i(p+k)_\mu(v_1\gamma(B)\gamma_\mu+v_2 B_{\mu\nu}\gamma_\nu)\xi
       +i x_3 p_\mu B_{\mu\nu}\gamma_\nu\xi .                       \tag{2}
$$
Indeed the degree-zero potential is a gradient. Its gauge
variation acts on a zero flat slot. The constant-profile curl
term of degree one is zero by type. A first gradient of the
profile reads $v$. On the constant profile the two slot
directions have zero coordinates on $C$ and the affine curl
reads $x_3$. This uses the projected polynomial convention
of [the local tests](marks.md), including the derivative of
the projection in the affine slot. At allowed momenta its
symbol on the finite grid is the periodization of the cover
kernel.

Set $j=J_0$, $L=L(j)$, $\tau=\max(|p|,|k|)\le1/10$.
The error in (2) has norm at most
$C_j|z|(\tau^3+e^{-cL^{1/3}})$. The third moment bounds
the Taylor remainder of the link wave and of the free
slot with its projection. The lifted profile arguments
stay within $C a_0$ of the root, so that its third
frequency derivative is bounded also in the profile
norm through two spatial derivatives. Use the spare
cover exponent for the excluded long terms. Take the
first step in the initial constant interval so its short
cut is the one of the reading. All these constants
precede the choice of $L$.

Take $p=\delta e_1,\ A=e_2$ with $\delta=L^{-1/10}$.
First evaluate (2) on the cover for $k=0,\delta e_3,
\delta e_1$. Retain the first value and the differences
of the other two from the first. Divide by $\delta^2$.
The respective spin factors and coefficients are
$$
 \gamma_2\xi\,(-v_1+v_2-x_3),\qquad
 \gamma_1\gamma_2\gamma_3\xi\,v_1,\qquad
 \gamma_2\xi\,(-v_1+v_2).
$$
Each matrix is an isometry between the chiral spaces.
Thus three norms bounded by $b$ imply
$|v_1|\le b,\ |v_2|\le2b,\ |x_3|\le2b$ in these tests.
Round to the two actual meshes, recomputing the profile
each time. The additional error before division is bounded
by $C_j|z|(\delta/n_0+n_0^{-2})$. By the choice of $L$
then the delay for $n_0$, all errors in the three tests
cost at most $|z|\delta^2/6$ each in Euclidean coordinates.
One can split complex waves into their real and imaginary
parts. Thus at least one derivative has a uniform positive
lower bound on unit vectors. A uniform second derivative
bound gives a fixed short segment on which that function
has modulus bounded below on a smaller ball, by Taylor's
formula and the uniform first derivative bound. The Haar
mass of such balls is bounded below on a fixed smaller
chart. This proves (1). The upper bound $\|Tz\|\le C_{D_0}|z|$
on the full space follows from [the retained estimate](source_limit.md).

## Two relations and a uniform split

Let the two relations be $O_1(f)+[S](\partial^c f)$ and
$O_2(f)+[T](\partial^c f)$ in the microscopic units.
Both vanish exactly, by reindexing with the two spin
transition signs. This is an identity of summed coefficients
with all spectator coordinates fixed. On a joint profile the
two shifts are made on this argument alone. If differentiated,
differentiate the entire identity.

Before summation their initial vectors are $(e_i;e_i,0)$
for $i=1,2$, where $e_i$ is a coordinate unit in dimension
two. Use the shifted profiles as actual original arguments
in [the effective projection](equations.md). The centered
stencil differentiates the linear reading exactly. Its raw
weight uses only a bounded enlargement of the profile hull.
The two effective vectors therefore differ from the indicated
ones by $O(L_N^{-9/10})$, and are uniformly independent.
Transport them to the bottom and denote their span by
$H$. For $h'\in H$ the original relation coefficients
cost at most $C_\eta H_N^{1/2+\eta}|h'|$ by the ordered
inverse. The singleton differences in (1) of the projection
proof, evaluated at level zero, give
$$
       \|Th'\|\le\epsilon_N |h'|,\qquad
       \epsilon_N=C_{D_0}H_N^{-1/20}.
$$
Here the zero relation is used before evaluation. For
$2\epsilon_N\le m$ (1) gives $C\cap H=0$, and the
dimensions add to five. For the unique split $z=c+h'$,
$$
 m|c|\le \|Tz\|+\epsilon_N(|z|+|c|),\qquad
 m|c|\le 2(\|Tz\|+\epsilon_N|z|).                                  \tag{3}
$$
This is [split_detected](../lean/Detection.lean), using independent
bases on the two input blocks. No bound on the inverse of
the combined matrix enters its hypotheses.

## The coefficient of the spin equation

For $y=x_N$ and $0<\epsilon<1/6$ put $r=y^{-1/6+\epsilon}$.
On the full row $F=Z\mathcal E_1$ the result is
$$
 F=\mathcal B_N(c_N)+G_N,\qquad |c_N|\le C_{\epsilon,D_0}r,\qquad
 |(G_N)_s|\le
 C_{\epsilon,\eta,D_0} r H_s^{1/2+\eta} M_{s,N}^{-1/20}.            \tag{4}
$$
For the charge $-1$ component take $z$ to be its effective
vector in the ordinary lift at zero, already multiplied by $Z$.
Each of the five summed forward multipliers costs
$C_j L^{-1/2}$, since there is no lower order in this block.
Then $|z|\le C_\eta H_N^\eta$ for every $\eta>0$.
The charge projection on the reference state uses the
finite axial action, of bounded norm on the exterior space.
Apply [the retained spin bound](retained_spin.md) to $F$
and the singleton estimate to its unprojected remainder
after removing this lift. They give
$\|Tz\|\le C_{D_0,\epsilon}(r+H_N^{-1/20})$.
Use (3) with $\eta<1/40$. It gives the coefficient bound
and $|h'|\le C_\eta H_N^\eta$.

For $G_N$ take the difference from the effective lift
minus the differences of the two exact relations in
the amount giving $h'$. This sign follows because the
latter differences equal the negative of their lifts
after summation. Their raw multipliers cost
$C_\eta H_N^{1/2+\eta}$ for every $\eta>0$.
The unrelaxed exponent $-1+2\eta$ in the singleton proof
absorbs $1/r$ together with an arbitrarily small part of
the $H_s$ allowance, since $y=x+B_g\log H_N$.
Add the full remaining charges by (5) of
[the microscopic proof](microscopic.md), including the
merged charge for axial order four. Use the common
winding comparison on the differences and reflect the
entire construction for the other output. This proves
(4) with the same bare placements on all returns. No
separated-only equation has been discarded in this split.
