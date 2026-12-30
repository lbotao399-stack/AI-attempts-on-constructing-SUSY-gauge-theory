# A four-insertion test for almost every sector

Li Botao, operator. OpenAI Codex GPT-6, AI author. 30 December 2026 UTC.
Adjoint overlap, #305 and #1686. Conditional analytic argument and
[formal reduction](SectorGap/Collision.lean).

## Claim and input

In the setting of [the seven moment tests](sector-cumulant.md), §§1–3,
one can use ordered words of **length at most four** to exclude
`GaussFour` in almost every sector of any admissible decomposition.
This includes one three-point test with an axial field. The length
bound is for the additional short-distance tests. The underlying
theory and its lattice convergence still require the full hierarchy.

Use the mass and axial columns of [OA Running witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
(1), (15)–(22) at `87ad622d2ea42bf9364c64fb61274cfc7c801cbb`. Use
[OA Short distance](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
(4)–(5) with these columns for lengths one through four and the
**same** selected lattice, including the mean subtractions and
adjoints. Assume the identification, comparison, reflection convention,
field, continuation and energy hypotheses in §§1–3 of the seven
moment tests. In particular all labels below have a preimage in
`Label.dim 6` for this selection, and the common physical reflection
interchanges the mass labels and fixes the temporal axial label.
The argument needs the indicated normalized Wick limits for fixed,
separated profiles. Existence of this physical schedule with these
estimates is open. None of this assumes a gap or an interacting sector.

Write $r=a_0 L^{-q}$ as there, $c$ for its mass normalization and
$c_A=a_0^3/(h^2 K_\infty^{\rm a})>0$. In each mass test multiply
$f(\cdot/r)$ by $\pi^2\log(1/r)/(cr)$, and in the temporal axial
test by $\pi^2/(c_A r)$. The limiting Wick rules then have unit
propagator normalization. The six-label limits are also used for
the logarithmic running test of §7, with that section's normalization.

## 1. Two vectors and their three real Gram entries

Take $t=1/4$, $b=e_2/4$ (spatial), $d=2^{-2(j+2)}$. Work in
coordinates rescaled by $r$. Let $f_s$ be a real nonnegative smooth
unit bump of radius $d^2$ about $se_0$, for $s=t,t+d$, and write
$f_s^b(x)=f_s(x-b)$. Use the actual normalized tests above. Write
$M_\pm,A$ for the two mass fields and the temporal axial field.
Consider the two ordered words
$$
 U=d^{3/2}M_+(f_t-f_t^b)\ d^{3/2}A(f_{t+d}-f_{t+d}^b),\qquad
 V=-2\sigma M_+(f_t+f_t^b),                                      \tag{1}
$$
where the sign $\sigma$ is specified just below. Every support is in
the positive half space, and $2d^2<d$. Time reflection reverses the
order and acts on the labels. Thus
$$
 u=Y((\Theta U)U),\qquad w=Y((\Theta V)U),\qquad v=Y((\Theta V)V)       \tag{2}
$$
are ordered rows of lengths four, three and two. In the first row
all four slots are spatial differences with the same step $rb$.
The scalar prefactors are included in the tests and conjugated in
the reflected half. The letters in $Y$ are the raw, lattice-centered
fields. Apply §3 of the seven moment tests to a pair of words, including
the mixed term. It gives the positive Gram matrix on almost every
sector. In particular, for any such sector $a$,
$$
 R_a=\operatorname{Re}(u_a-2w_a+v_a)\ge 0,\qquad
 \operatorname{Re}v_a\le 2R_a+2\operatorname{Re}u_a .               \tag{3}
$$
These are the tests on $U-V$ and $2U-V$. Averaging $R_a$ uses only
the **first** moment of each of the rows in (2).

## 2. Short contractions, with the odd-pair sign retained

Use time direction 3 of `gammaSpin` in
[U01](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean),
mapped to continuum time 0. The spin polynomials in one color are
$$
 M_+=-X_0X_1,\qquad M_-=X_2X_3,\qquad A=X_0X_3-X_1X_2 .
$$
Indeed $C=\operatorname{diag}(-J,J)$ with $J_{01}=1$, $J_{10}=-1$
and zero diagonal, and $C\gamma_4\Gamma$ has both off-diagonal
blocks $J$. On the four letters $C\gamma_4$ acts by
$(-X_3,X_2,X_1,-X_0)$. Reversing the order of the factors gives
$\Theta M_+=M_-$, $\Theta A=A$.

For an ordered odd pair take $\sigma\slashed x C^{-1}/|x|^4$,
$x=x_{\rm left}-x_{\rm right}$ after normalization. For field order
use $\sigma=-1$, as in [OA Physical charges](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md)
(1)–(2). The kernel printed before Running witness (21) has the
opposite sign. For a Wick rule with that sign take $\sigma=+1$
throughout, including (1) above. Two and four bilinears alone cannot
distinguish these conventions. The sign of the three-point term
matters here. All words must use the same convention.

At displacement $-de_0$ the $03$ and $12$ entries are respectively
$\sigma d^{-3}$ and $-\sigma d^{-3}$. In the product $M_+A$ there
cannot be two contractions between the vertices since $A$ has only
one minus letter. The two single contractions come from
$-X_0X_1 X'_0X'_3$ at positions $(1,4)$ and
$X_0X_1 X'_1X'_2$ at $(2,4)$, with Pfaffian signs $+,-$.
After multiplication by $d^3$ and setting the remaining letters at
the common point, each gives $-\sigma M_+$. Similarly the reflected
pair $AM_-$ gives $-2\sigma M_-$. Only a common color contracts,
so the resulting operator is the sum over the original three colors.
There is no extra color factor in the coefficient.

This calculation is an identity in the limiting **separated Wick
moments**. To check the limit, first take $q\to\infty$ for each fixed
$j$. Denote the resulting moments by $u_j,w_j,v_j$. In their Wick
sums, every line joining opposite time halves has length bounded
below by $2t-2d^2$. The two choices of different shifts in the
positive half have separation at least $|b|-2d^2$. On a common shift
the displacement is $-de_0+O(d^2)$. Homogeneity and smoothness on an
annulus show that the normalized short kernel differs from its axial
value by $O(d)$ uniformly on the bumps. At most one such short line
occurs per two-letter word. Missing that line costs $O(d^3)$ from
the two prefactors. The remaining cross-half kernels converge uniformly
to their values at the centers. These assertions apply separately
to each of finitely many configurations and pairings. Unit mass of
the bumps justifies integration. Both same-shift choices have positive
coefficient, which explains the **sum** in $V$. Hence
$$
 \lim_j u_j=\lim_j w_j=\lim_j v_j
    =4\cdot6\left((2t)^{-6}+((2t)^2+|b|^2)^{-3}\right)
    =\frac{290304}{125}=:v_*>0 .                                 \tag{4}
$$
In particular $r_j=\operatorname{Re}(u_j-2w_j+v_j)\to0$.
Every two-slot subword of $(\Theta U)U$ has limiting moment tending
to zero. The two same-side moments vanish already at fixed $j$ by
chirality, since one mass and one axial bilinear have unequal
numbers of the two chiralities. The four cross-half moments have the
factor $d^3$ and bounded kernels.

## 3. Transfer to an arbitrary decomposition

Fix a decomposition as in `SectorContinuation`. At each fixed $j$ use
the translated reflected control from §4 of the seven moment tests
on **seven pairs**, the row for $v$ and the six subwords just identified.
A time translation first moves each pair into positive time. The
large separation in the bound is sent to infinity after the overall
scale limit. The controls have length four. Their first moments and
the free factorization at large separation imply mean square
convergence to the seven corresponding mixture values $c_{ji}$.

Add the seven squared errors to $|R_a(j,q)|$. This nonnegative
random variable has integral tending to $r_j$ at fixed $j$ by (3)
and the mixture averages. Choose increasing $q_j$ making the integral
less than $r_j+1/(j+1)$. One further subsequence tends to zero almost
everywhere by convergence in measure. This is `diagonal_with` in
[Concentration](SectorGap/Concentration.lean). For every sector on one
conull set we have $R_a\to0$, $v_a\to v_*$ and all six pair moments
tend to zero. If `GaussFour` held there, the spatial differences
would force $u_a$ to equal the sum of the three products of these
moments by `gauss_euclid`. Then $u_a\to0$, contradicting (3)–(4).
No measurability of the predicate `GaussFour` is needed.

The proof never takes a point limit of physical fields and never
exchanges the collision and continuum limits. In particular the
constants in OA Short distance (5) may deteriorate with $j$. There
is no uniformity assumption in $j$ or in the decomposition.

## 4. What is checked

* [Collision](SectorGap/Collision.lean) specifies the Gram inequalities,
  three ordered words, pair controls, limits and their quantifiers.
  `CollisionTests.length` checks the insertion counts. The theorem
  `collisionSectors` concludes `Programme.CumulantSectors` conditional
  on these inputs. [ZeroMass](SectorGap/ZeroMass.lean) transports each
  indicated row on the same selection. [Leaves](SectorGap/Leaves.lean)
  uses this together with `MasslessRunning` in `collision_of_leaves`.
* [check_collision.py](check_collision.py) evaluates the finite
  Wick sums at the centers by exact rational Pfaffians. It checks the
  reflection, short spin contractions, both signs, (4)'s reference value,
  and the Gram and Wick comparisons at $d=2^{-4},2^{-6},\ldots,2^{-12}$.
  These are finite tests. The limits follow from the argument in §2.
* The identification of the test rows and the derivation of the
  reflection inequalities and the Wick limits from the stated analytic
  inputs are on paper. No estimate of the actual integrated lattice
  history, no convergence in the physical mass comparison, and no
  superior bound for an arbitrary lattice state are inferred from
  a finite check.
