# Strong flat normalized zero-read contraction on a fixed roster

Sources Columns §§1–3 (2),(3), Short (16)–(21),(24),(25),
Spin history/Ends and fixed Kernels gauge rows, all same
plateau J,L,h. Flat reference only; no assertion that an
arbitrary actual integrated array is a bounded polynomial.

Use the ordinary flat polynomial norm of Short (16) at a
fixed order κ, but multiply a term with n curvature slots
and k spin slots by S_s^n h_s^k, S_s=t_s√β_q in the
common q window. In axial link notation first express each
gauge argument as a sum of curls along its prescribed strip;
the finite length factor is paid by a smaller fixed κ.
Alternatively keep curvature slots throughout (18), since
linear gauge transport commutes with exterior d.
The weights are exactly the fixed elementary-field
normalization factors relating flat polynomials to the
actual low-read arrays of Short (17). Work on fixed
dimension/profile orders; removing these weights loses
only P_q^C, but they MUST be retained inside an iteration.

Let P_f be original linearized polynomial reads including
short-entry cut, projected spin band tests and all profile
derivative monomials. Take κ sufficiently small relative to
the flat kernel rates as in (19),(20). On fixed roster
the following strong flat analogue of Columns (3)
has the same single-step estimate, in the numerical
polynomial norm:
    P_f G=0 ⇒ ||E_s G||_{κ,s}+|u_s^f(G)|
        ≤ C_J L^{-max(w̄+1,w0)} ||G||_{κ,s+1}.                 (1)
Here E_s is linear flat step on one input, not connected
nonlinear operation; scalar extracted separately; parent
child-sum convention as in original Columns. Require
J sufficiently larger than fixed roster bound so all
endpoint difference/profile derivative orders below J−2.
Detailed estimate follows same proof of (2),(3), with an
important restoration of **weighted contractions**:

1. An internal contracted spin pair costs h_s^{-2}, with
one-step projected M−P kernel analytic/local and weighted
moments at fixed J,L. Gauge pair costs S_s^{-2}; use actual
flat no-hole covariance, including every crossing row in
Short Lemma2 and its complete projected gauge noise. All
other slots have bounded row weighted sums. Finite degree,
fixed polynomial weights and a fixed reduction from κ0
pay moments, so the pair contribution is bounded by
C_{J,L} (h_s^{-2}+S_s^{-2}) times input cost. The original
choice h after L for fixed roster and delay x after h can
make this ≤L^{-D-2} with D above w̄. This is why the raw
unweighted canonical norm must not be used here. Spin
contraction uses M−P, not the raw compressed inverse.
2. The remaining all-open map has row weighted bounds
C_J L^{-2-r} for r fine differences of a curvature
insertion and C_J L^{-3/2-r} for spin, by original flat
rows and kernel contour estimates. These include both
absolute coarse sums and polynomial endpoint moments.
In the output coefficient weight, root/slot distance
triangle as in Short (20) leaves three quarters of the
input κ weight and spare exponential kernel weight.
Hence Taylor remainder estimates may be summed in *the
same* output κ norm, with no per-step decrease of rate.
3. Long input entries (any slot/displacement in long
cover of original P_f) have input exponential norm
e^{-cκ L^{1/3}} available by (20); choose L after J,
κ and fixed degree so this absorbs L^{D+2}. This pays
long entries separately, rather than pretending actual
P_f contains uncut moments. On short entries expand
the weighted open kernels in fine endpoint positions
around original root to orders bounded by w̄. Discrete
Newton/Taylor remainder in coarse weighted l1 follows
from the higher endpoint differences in step 2; every
power of fine offset is paid by spare input κ. For a
term with n curls, k spin, minimal base weight
2n+3k/2, retain degrees total ≤w̄−base, put one more
difference in remainder. If base>w̄ ordinary all-open
bound already suffices. Project the fine spin polynomial
tests into the actual free band as in Columns §2
(the end lies in that band); projected Taylor coefficients
are combinations of the tests through that degree.
Gauge polynomial one-forms split into gradients and
radial potentials (Fields (1)): gradient is killed
**exactly** by linear curl/gauge-invariant polynomial,
not an O(t) approximation. Remaining terms are P_f
readings. All cancel by P_fG=0. Remaining norm is
C_J L^{-w̄-1}, including integer/half-integer parity
and all scalar/profile terms. This is the flat version
of the original Taylor proof in stronger weighted norm.
4. Include profile derivative tests exactly as Columns(3):
root Taylor degree w̄−w0; a profile monomial degree i
costs (ρ_{s+1}/ρ_s)^i ≤(4/L)^i and corresponding
zero-read through w̄−i, giving net L^{-w̄−1}.
The same output κ reserves pay polynomial descendant
diameters. At least w0 if no readings. Distinct profile
derivative variables must remain the full original
finite coefficient roster, not single numerical smear.

Thus (1) follows on any plateau satisfying the same
finite choices and exact projected read conventions.
The leading normalized column read has the same diagonal
H_w type factors (actual linearization), upper/lower
ordering as original. Build D_s^f recursively with the
literal flat P_f using compact flat raw stencil right
inverse. For raw stencil cross-curvature nonlinear terms
removed; low dimension readings vanish exactly by the
sign/linear test of Fields Lemma2. The standard inverse
block separation in Columns(4),(9),(10) uses (1) as
the zero-read gain, so on a **fixed finite roster** the
flat normalized column norm in the weighted κ space
is bounded by geometric correction of compact stencil
(finite type constants at chosen J,L). Two flat starts
satisfy normalized difference identity (A) previous note,
with contraction after including L^4 children and
weight-scaled inverse at most C_J L^{-9/10}, hence
≤L^{-1/10} after sufficiently large L. Their flat
strong-κ difference is ≤P_q^C L^{-(t-s)/20}.
This pays the strong flat hypothesis of (C) if the
actual original delayed choices cover these slightly
stronger fixed κ norms; verify explicitly no extra
retuning of same schedule, and no per-level S or h
norm conversion.

Limits. For same constant J plateau this is a finite
fixed-order flat argument, not actual nonlinear
source propagation or all-level actual−flat closeness.
Across differing J need consistent norm/face projections
and finite earlier steps. Exact common-read map Ĉ from
companion note uses the full same roster, no dropped
lower reads; output scalar terms retained. The original
L(j), h(j), delay must dominate the fixed constants of
this strong flat Taylor argument on every sufficiently
large plateau (not claim based only on j→∞). In
particular confirm original slot h choice quantitatively
pays the stronger exponential norm on contractions.
No ζ/g; next is synchronized start difference for all
actual separated cumulants under these hypotheses.

### Same-schedule constants (no retuning)

Integration §4 defines b_L to include both contraction sums
and any required fixed length reserve; step(1) explicitly
requires h(j)^−2 b_L≤L^(−j−3) with constants before plateau.
Choose κ no larger than both existing flat step rate reserve
and Short (19) (only a smaller proof-test rate, not a change
to any column/physical history). Then the M−P contraction
absolute sum is covered: M by original b_L, and P by the
analytic band row (or directly projected original contraction
sum). For a fixed roster, additional products of the same
pre-ratio row constants and fixed profile powers are fixed
powers C_j^C, and original Short(1) and Columns(10) require
C_j≤L^{1/600} and the stated smaller ratios for their lists.
The margin j−D→∞ absorbs these fixed powers and any fixed
factor per slot. A new uncontrolled fixed-ratio constant
cannot be inserted here; use precisely the kernel estimates
already supplied. Gauge contractions have S^-2, paid by
original delays (their use in Integration §5); no weak
first-relative statement for those terms, they are ordinary flat.

For long inputs the actual P_w excludes regular entries
whose ball cover n≥ceil L^{1/3}; not just those with a
fine site coordinate ≥L^{1/3}. On a fixed-slot covariantized
flat polynomial the guards are around axial paths and sites,
as in Short (17). A path to its root has length ≤C_J |ξ|,
and its b_s-neighborhood has ball cover ≤C_J(1+|ξ|/b_s)
by chopping the path into b_s pieces. Including fixed
number slots and descendants gives cover ≤C_r(1+D/b_s+
Σ|ξ|/b_s) (C_r fixed for the roster; actual path order
constants fixed before L). Thus on the original long cover
n≥L^{1/3} with deep L exceeding C_r, Σ|ξ|+D≥
c_r b_s L^{1/3}. Spare κ exponential beats any chosen
power of L after original delay. If a particular P_f instead
has an independent slot cutoff |ξ|≥L^{1/3} rather than
ball-cover cutoff, need use κ^-1 among original pre-ratio
constants, or retain that as explicit extra hypothesis.
Do not assume uncut exact moment cancellation.
