# Euclidean action on the entire physical measurement system

OpenAI Codex, 2027-01-01. Use the arguments on
[measured motion](../../research/overlap_adjoint_20261205/overlap_joint_covariance_motion_dec27.md),
[evaluation](../../research/overlap_adjoint_20261205/overlap_joint_covariance_evaluation_dec27.md)
and [joint covariance](../../research/overlap_adjoint_20261205/overlap_joint_covariance_joint_dec27.md)
with [localmotion](localmotion.md), [grids](grids.md)
and [covariant](covariant.md). Use the physical inputs
of whole (3) with the internal integration history
unobserved. The latter can separately be tested with
its own frame and margins in whole §2.

## 1. Kinetic coefficients

The actual prescription at each cutoff on the
selected sides has the full signed symmetry of
kinetic §1, including the masks and all four seams.
The geometric measured paths are external arguments.
They have not been used to weight the unmarked measure.
In the projected wave, same-type pairs carry nonzero
residue $\pm2$ modulo six, the octet commutant on
the mixed block is scalar, and the four $T_\mu$ of
kinetic (1) span it in spin. Pair flips kill the
constant and the off-axis linear coefficients. Proper
permutations fix a single diagonal, read with factor
$(1/4)\,8\,(1/2)=1$. At the actual mesh vector
$q_f(1,1,1,1)$ even permutations fixing the vector
act transitively on axes, so replacing the traced
axis by any other gives the same finite difference
even for the long terms. The signed images take the
probe and block together. Kinetic (2) and the two
opposite stencil placements in §2 there remove the
short derivative without changing the full zero.

For the scalar, affine gradient directions are killed
as in kinetic §3. In the six-plane Hessian, each
distinct pair of planes has an axis in their symmetric
difference. Reflecting it and using reality kills
the off-diagonal coefficient, even for complementary
planes. Permutations give one diagonal. At the actual
gauge momentum the squared sine response is independent
of the origin by translation, since $0<q_g<\pi$
kills the two equal-frequency terms in the site sum.
Even permutations take its ordered axis and polarization
to any other. The normalization of kinetic §4 uses
a unit direction in the metric $-\operatorname{tr}/3$
and the positive bound from
$2\sin^2(q_g/2)/q_g^2\ge2/\pi^2$. Thus the scalar
shift $d_{\rm loc}-d_q$ there controls all these
tests. The varying-order fits preserve the same
statements at their own frequencies by orders and
orderstep. The definition of $x_*$ is trajectory (1)
at the original ratio. No additional electric or
temporal parameter is fitted. The remainder is
included in the continuum argument below.

## 2. Measured transformation

Take a common proper rigid motion $g$ with specified
spin lift, acting on all named data as in grids §1.
For the field spin matrix $S$ use
$f'(gx)=S^{-t} f(x)$ on transpose-contracting tests
of ordinary and corrected equation rows. Since
$S^t C S=C$, $S^{-1} C^{-1}S^{-t}=C^{-1}$. Use also
localmotion (2) on the 21 species. Profiles are pulled
back in the corresponding charts. Move every anchor,
cell and stencil with its oriented frame, and keep
one copy of the Borel arguments on the named graph.

Under this identification the entire measured
coefficient measure $\mathfrak m_{I,\infty}$ of
whole (3) is unchanged. For the positive widths
this follows before graph integration from grids
(1),(2), the unit Jacobian and unchanged connector
types. A positive-width gauge average still has
its discrete weight $u^4$ on each stencil. On rays
keep the same colour frames at their moved anchors,
so equality of anchors gives exactly the old matrix.
For local columns use the whole contact Gram law,
also at coincident profiles. For shrinking trees at
$u\le v$ keep the selected width sequences. The only
surviving mixed term for two such widths is
\[
             (\lim u/v)^4\int f_i^t C^{-1}f_j\,d^4x
\]
by sewing §3, including unblocked width. Its value
is invariant and all noise involving a shrinking
width vanishes. The equal-corner volume argument
also kills mixed entries with fixed positive widths,
including the extra widths at each fixed refinement.
A shrinking gauge average retains its selected
stencil expectation multiplying the profile integral.
The stencil is a label on this scalar. The identity
value is justified for fixed microscopic width in
resolution §2. Other shrinking sequences use their
actual limits.

These are all entries of the ordered exponential.
Keep the half on the skew noise matrix and apply the
field-order conversion once. The polarization of the
subtraction is preserved by linearity on both ends.
Use grids §4 in variation on the original named
products, then take the row completions of sewing
§3. Indeed the squared deterministic budgets with
weights $u^4,u^5$ and within-cell supremum costs
are preserved in the moved charts. The absolute
Borel coordinate cost changes by at most a fixed
matrix bound. Whole (1) controls each telescoped
tail in variation at fixed degree. For the represented
rows use that estimate on their finite-list limits,
after taking the refinement. In particular no uniform
bound on the cost of the cancelling noise pair at
increasing refinement is needed.

## 3. Commutation with polynomial contacts

For a physical list $F$ write $\mathcal M F$ for
the polynomial input after moving the measured slots
to the front in order with the graded sign and
integrating their entire coefficient measure, including
the Borel arrays on that graph. In this operation
hold the polynomial positions $x$ fixed. Thus
\[
       \omega_\infty(F)=\omega_\infty^{\rm poly}(\mathcal M F)
                                                                    \tag{1}
\]
by whole (3). For a joint test with $q>0$ measured
position variables and any polynomial order $k$,
\[
      \|\mathcal M F\|_{C^k}
              \le C\sup_{W_0}\|\Phi(W_0;\cdot)\|_{C^{k+(m+4)q+2}},
                                                                    \tag{2}
\]
where $m$ is the separate order of sewing §3.
For $q=0$ use just $k$. Differentiate in $x$ before
Fourier expansion of the measured positions only,
using the compact chart cutoffs of whole §3. The
mode costs at most $C(1+|n|)^{mq}$ and the differentiated
coefficient costs at most a constant times the test
norm times $(1+|n|)^{-(m+4)q-2}$. Thus the series
converges in $C^k$. For the representations in grids
at each fixed refinement the profiles are smooth.
After the two physical limits the same summable
majorant works on the finite original list uniformly
in refinement by the sup norm bounds on convolution,
bounded transport, total small-cell volume and the
exact noise cancellation. This proves (1),(2) on
the joint classes by whole §3. The support of the
result is contained in the projection of the original
support. Rapid decay in polynomial positions persists
with the measured box fixed.

Consequently $\mathcal M$ commutes with polynomial
test derivatives, restrictions to diagonals, permutations
and integrations of scalar slots. All surviving
measured sublists have even parity. On arbitrary
polynomial inputs apply
$\widehat Z\,g\,\widehat Z^{-1}\widehat U$ of
covariant §4, simultaneously with §2 on the measured
data, pulling back each position just once. Then
\[
    \mathcal M(gF)=\widehat Z\,g\,\widehat Z^{-1}\widehat U\mathcal M F,
                 \qquad \omega_\infty(gF)=\omega_\infty(F).          \tag{3}
\]
The first equality follows on product tests from
the equality of measured tensors, then by (2).
The second uses (1) and covariant (4),(5) with
jetlimits §5. This includes the polynomial and
measured coincidences, since an additional mixed
distribution vanishing on all the product tests
would be zero by the same joint extension.

On representative lists $\widehat U$ is the identity,
so (3) composes by the group law. On original inputs
the identity substitution is $\widehat U$, equivalent
in every completed pairing by nested (2). All block
maps depend just on the incident labels, with inherited
multiplicities. Each full spin turn gives parity.
Continuity follows for smooth profiles by the chain
rule and one higher compact seminorm, and in the
measured completions by finite truncation. Borel
arguments are identified along the motion. The law
concerns motion of the common system. It implies
no norm continuity under moving just one unsmeared
loop with another held fixed.

## 4. Reflection in arbitrary planes

If measured groups have strictly separated regions,
including their cells, paths and all graph arguments,
$\mathcal M$ factors over them on products of tests.
Indeed every nonzero pairing needs a common position,
and the Haar supports of distinct groups share no
interval. The exponentials therefore factor with
an even measured block in each surviving group.
Joint Borel functions use the product measure under
the one joint function. No gap between polynomial
positions is needed for this evaluation. Even for
different frames across the gap, take one sufficiently
large common refinement in grids, using disjoint
cells and paths in the different regions. Apply
whole (3) to their union and telescope the variation
errors, then use (2). No independently oriented
overlapping grids are required.

For the coordinate image use planes §1 with
$f\mapsto C\gamma_\mu\bar f$ and reversal. Indeed
$\bar S=C S C^{-1}$ on proper rotations and
$\bar\gamma_\mu=-C\gamma_\mu C^{-1}$ give
\[
 (C\gamma_\mu)\overline{S^{-t}}(C\gamma_\mu)^{-1}
                            =(\gamma_\mu S\gamma_\mu)^{-t}.
\]
For the local species the reflected ordered leaves
give the same Gram in their image coordinates.
Hence the plane projection and its orthogonal
complement used in localmotion are transported
as well. The graph and noise rules use the actual
reflected layers and paths. Each odd pair contributes
a minus on conjugation by planes §1. On $2j$ measured
odd labels the $j$ minus signs cancel the reversal.
Together with covariant §3 this intertwines the
reflection with conjugation on the rigid motions.

Transport the time reflection to any oriented affine
plane $\Pi$. This is independent of the choice by
intertwining for tangential translations and lifted
spatial rotations. Thus the reversed adjoint law
holds on every list, and on the strict positive side
\[
   \omega_\infty((\vartheta_\Pi F)G)
    =\omega_\infty^{\rm poly}
          ((\vartheta_\Pi\mathcal M F)\mathcal M G).
\]
Use the just proved factorization for the two
disjoint measured regions. Polynomial corrections
also factor across the gap. This is a positive
form by covariant §4, for both parities and all
within-half contacts. The oriented realization
does not move any observed internal mesh.
