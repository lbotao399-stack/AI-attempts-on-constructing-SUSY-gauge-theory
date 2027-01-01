# A finite comparison of the chiral coefficient with a magnetic reading

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Input tree 747e247c45d690b88a3ad44f001cd91c44c95351. Independent review pending.

We give a different sufficient test for the magnetic argument of
[Nonvanishing §§1–3](../mass_gap_20261227/gap_nonvanishing_dec27.md).
At each fixed resolution it uses one separated magnetic pair, finitely
many movements of one of its profiles, an ordinary matrix in the physical
theory, and individual current shells on a basis of primitives. There is
no limiting magnetic functional in the test. In particular it requires
neither an upper estimate for all magnetic words nor a bound on the
magnetic action of every null field. It gives an error inequality even
when the measured Ward identities are inexact.

Throughout, A is the selected physical antiperiodic construction. P is
the fixed magnetic test torus of
[Pair §§1–2](../mass_gap_20261227/gap_twisted_pair_dec27.md) with periodic
spin and one magnetic flux, on the same bare couplings and fine spacings
as A. Use its own full massless vacuum denominator and the A field maps.
There is no replacement of the physical state by P. Work in the unreflected
convention $\varphi=\mathsf M_+$, $q=\bar{\mathsf Q}_-$ of
[Ring](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md).
Reflect all chiralities and the index for the negative mass channel.
Every limit in the bare readings is cutoff first, then the A period index.
The P period stays fixed. The following proof is conditional on the A
field and charge statements cited below. Its P requirements are displayed
as errors of explicit finite measurements.

## 1. Moving the signal in three steps

Normalize the two smooth nonnegative physical profiles of Pair to
integral one, denoting them by $f,g$. At any stage write
$p(v,w)=\omega_P(\varphi(v)\varphi(w))$ using the moving pure marks
of Pair (2). Write $s=p(f,g)$. Positivity of $s$ at one regulator
does not by itself give a positive floor.

Choose disjoint smooth unit bumps $\chi_1,\chi_2$. Denote by $A_r(z)$
the product with these profiles scaled as $r^{-4}\chi_i((x-z)/r)$,
averaged over a fixed finite set of proper rotations with nonnegative
weights summing to one. Choose that average to project the centered
A fields through dimension six to the rotation scalars. Such a finite
choice exists since the Haar projection is in the convex hull in a
finite-dimensional matrix space. The discrete charge projection may
be included as well. It acts trivially on the product. No rotation
invariance of P is used.

For each rotated pair $v,w$ occurring at $z=0$, choose a unit bump
$h$ in a third small ball away from both original and target supports.
Then exactly
\[
 s-p(v,w)=p(f-h,g)+p(h,g-w)+p(h-v,w).                               \tag{1}
\]
The difference in each term is the divergence of a smooth vector
test supported away from the other profile. In fact the complement
of the closed ball containing that other profile is connected. Join
the two supports of the difference by paths there, use a finite
cover by boxes, and transfer the integrals of a partition of unity
to a root box along a tree using unit bumps in neighboring overlaps.
Each resulting zero-integral box function is a divergence. In a
box, subtract its integral in the first variable times a unit
bump in that variable and integrate the difference from the left.
Recurse on the marginal in the remaining variables. The final
marginal is zero and every primitive has compact support in the
box. This proof permits periodic charts.

Thus the three errors are finite *integrated* descent readings.
For a difference $\partial_\mu V_\mu$ beside $\varphi(w)$ one can
use $q_\mu a_\mu=\partial_\mu\varphi$ with $q_\mu\varphi=0$,
where for each coordinate one takes the appropriate linear
combination of the two spinor Ward identities of
[Algebra (13)–(14)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
The sign is minus on moving the derivative from the profile to
the field. The test itself uses the original difference profiles
of (1), so no continuum product rule is imposed at cutoff.
Let $E_{\rm move}$ be the weighted sum of the three absolute errors
for each orientation. Then $|s-\omega_P(A_r(0))|\le E_{\rm move}$.
Only fixed profiles are used at a chosen $r$.

## 2. A finite set of A detectors and shell subtractions

Work on the centered quotient $\mathcal Q_6$ and choose linear
coordinates. Take finitely many separated A tests $(g_l,W_l)$
with smooth $g_l$, whose matrix
\[
 B_l(D)=\omega_A(\overline O(D;g_l)W_l)
\]
has full column rank. They exist by the definition of the quotient.
Fix a bounded left inverse $B^\dagger$. For a translated cluster
$X(z)$ let $b(X)$ have entries
\[
  \int g_l(z)\big[\omega_A(X(z)W_l)-\omega_A(X(z))\omega_A(W_l)\big]\,dz.
\]
The connected subtraction is part of this measurement. One may
instead use centered spectator combinations $W_l-\omega_A(W_l)1$.
In particular the unknown $\xi$ need not be supplied to form a column.

Choose a radial smooth kernel $\psi$ of integral one with moments
of orders one through eight zero. A finite signed sum of distinct
positive dilations of a radial unit bump gives it by Vandermonde
inversion. Put $B_{r,l}(D)=\omega_A(\overline O(D;g_l*\psi^r)W_l)$
with unit-mass rescaling as above. Then $B_r-B=O(r^9)$ for these
fixed smearings by Taylor's formula in profile seminorms. Use a
bounded left inverse of $B_r$, for instance
$(B^\dagger B_r)^{-1}B^\dagger$.

Let $\mathcal R$ be the centered neutral scalar space of Ring and let
$D_1,\ldots,D_p$ be a basis of $\mathcal R\cap\ker q$. By Ring,
Theorem 1(b), take $D_i=qY_i$ with $w(Y_i)\le11/2$. Choose a
linear projection $\mathcal P$ onto that subspace, and let $c_i(r)$
be the coordinates of
\[
              \mathcal P B_r^\dagger b(A_r)=\sum_i c_i(r)D_i .      \tag{2}
\]
For a second interior scale $\rho$ use
\[
 H_{\rho,i}(z)=
 J_\mu(\partial_\mu F^{\rho,z})\,
                 \overline O(Y_i;\psi^{\rho,z}) .
\]
Here $F^{\rho,z}(x)=F_0((x-z)/\rho)$ with $F_0=1$ near the kernel
support, and $J$ is the normalized current of $q$. Its derivative
support is disjoint from the inserted field. In A the vacuum number
of this shell is zero, and
\[
                    b(H_{\rho,i})=B_\rho(D_i)                       \tag{3}
\]
exactly for sufficiently small $\rho$ by the separated flux identity.
In P measure the **product itself**, using the A columns for $Y_i$,
without assigning any measured value to $qY_i$ there.

By [Expansion, Theorem 1](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
and Ring §6,
\[
 \left|B_r^\dagger b(A_r)-\sum_i c_i(r)D_i\right|\le C r^{9/10},
 \qquad \sum_i|c_i(r)|\le C r^{-21/10}.                              \tag{4}
\]
Here are details of the use with smooth bumps. Expand the first
orientation to order six, then rotate its coefficient using A
covariance and average. Project to neutral charge. The constant is
$\xi$ by the A Ward identity. The centered scalar coefficient $D_r$
has norm at most $C r^{-2-1/10}$ since scalar weight starts at four.
For finitely many tests separating $\mathcal Q_{13/2}$, insert the
variation of the spectator in that expansion. The product of the
two chiral fields is closed. The A vacuum Ward identity therefore
gives $\|qD_r\|\le C r^{9/10}$. The inverse on a fixed complement
of the kernel is bounded in finite dimension, giving (4) for $D_r$.
Replacing point evaluation by $\psi^r$ on the centered coefficient
costs $O(r^9 |D_r|)$ after the center smearing. Applying the bounded
left inverse proves (4) as written. This proof uses no P estimate.

## 3. The only cross-geometry comparison required

For a finite P stage write $p(X)=\omega_P(X(0))$ for a cluster
placed in a common small chart. Let $\ell$ be any linear row on
$\mathcal Q_6$ in the chosen coordinates. It can depend on the
stage. Define
\[
 \begin{split}
 E_A&=|p(A_r)-\omega_A(A_r)-\ell B_r^\dagger b(A_r)|,\\
 E_i&=|p(H_{\rho,i})-\ell B_\rho^\dagger b(H_{\rho,i})|,\\
 E_{\rm shell}&=\sum_i |c_i(r)|\,|p(H_{\rho,i})| .
 \end{split}                                                       \tag{5}
\]
For a **numerical test** avoid using $\xi$ even in $E_A$.
Replace the vacuum A number by a measured A pair with fixed
separated profiles of integral one. Add the error of this last
measurement when comparing to the limiting coefficient. Alternatively
use the difference of the two vacuum readings only in the proof of
the common local expansion. In (5) one may take $\ell$ to consist of
the measured P one-point functions of fixed A-centered basis lifts
against the same unit kernel, with the placement averaged by translations.
At finite spacing choose common translations on the fine lattice.
In the presence of a seam translate its representative by the
corresponding center change of variables. For the estimates below
one may simply define $\ell$ at one placement and account for any
change in (5). A single row must work for all these readings.

The shell errors are divergence tests with an **empty insertion
region** on the periodic complement. Indeed replace $F^{\rho,0}$
by $F^{\rho,0}-1$. Its derivative is unchanged, and its support is
away from the field. This requires periodic spin, and makes no
assertion of current conservation on the regulated theory.

**Finite inequality.** With the A readings of (2)–(4),
\[
 \boxed{\quad |s-\xi|\le E_{\rm move}+E_A+E_{\rm shell}
             +\sum_i|c_i(r)| E_i+C\|\ell\|r^{9/10} .\quad}           \tag{6}
\]
Indeed (3) gives $B_\rho^\dagger b(H_{\rho,i})=D_i$. Insert (5)
for each term of (2), use (4) on the complement and then (1).
All error terms can also be kept signed before a final absolute
value. In particular no norm of a P functional on an infinite
operator space is needed.

It suffices for strict positivity in A to have a cofinal rectangle
of stages with $s\ge s_*>0$ and right hand side $<s_*$ by a fixed
margin. For equality of the limiting measurements one may take
arbitrarily small $r$, $\rho\le r^4$, both on interior levels.
It suffices that the ordered upper limits of $E_{\rm move}$ and
$E_{\rm shell}$ are zero at each fixed choice, that $\ell$ stays
bounded and that $E_A=O(r^{9/10})$, $E_i=O(\rho^{9/10})$ in those
limits. The weighted sum is then $O(r^{3/2})$. With the old inputs
these are consequences of [Functional (9)](../mass_gap_20261227/gap_periodic_functional_dec27.md)
and [Nonvanishing §1](../mass_gap_20261227/gap_nonvanishing_dec27.md):
use the same coefficient in the A detectors and the empty P test,
and take $\ell$ to be the translation-invariant one-point row.
The new test itself uses no arbitrary P spectators and permits
nonzero residuals on a single resolution.

**Scope.** In the comparison (5), smallness is a genuine local
matching condition. Assigning a row after seeing only the chiral
pair and ignoring the shell tests would have no force. Positivity
on a finite magnetic lattice does not prove the required floor.
The corrected common-frame, signal and matching estimates on one
trajectory are not established by this algebraic reduction.

## 4. Which corrected inputs would discharge the test?

All references in this paragraph are to the input tree above.

* The signal in (1) needs the **normalized** magnetic lower estimate of
  [Pair (10)](../mass_gap_20261227/gap_twisted_pair_dec27.md) on the
  common pure mass calibration. See the [variable schedule calculation](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-P-Band-and-pure-calibrated-magnetic-pair-lower-dec31.md)
  §§2–5. The fixed cost, stationary, magnetic seam and terminal estimates
  must refer to those fields and that denominator. The AP signed contact
  lower estimate on a *given kernel* has no implication for this floor.
* In (2)–(4) use the A charge and field maps at zero energy. See the
  [vacuum selection §5](../actual_precone_vacuum_and_first_marked_chronology_20261231/precone-actual-magnetic-vacuum-zero-selection.md)
  for the fixed-family trace, small-cell and Gram hypotheses. The
  [high-field expansion](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md)
  and [charge comparison](../actual_corrected_common_gap_original_antecedents_20261231/original-all-high-Symmetry-thin-charge-matrix.md)
  are used through the detectors at dimension 13/2. For (4) this includes
  the scalar exactness argument, which uses the curl of the supercurrent.
* For the errors in (5), a sufficient route is the common A/P local
  expansion with the same output columns, and separated periodic
  conservation for the empty complement and the movements. The
  [corrected magnetic derivation §§4–6](../actual_corrected_common_gap_original_antecedents_20261231/magnetic-Pair-Band-Functional-Nonvanishing.md)
  lists the remaining input conditions. In particular a comparison for
  couplings without the marked lifts gives no estimate of the discrepancy
  on the shell columns. The test does not use a spectral gap.
