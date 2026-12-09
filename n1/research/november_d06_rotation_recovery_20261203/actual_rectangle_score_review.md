# Independent R94 proof/scope review — Wilson–Majorana D06

**Reviewer:** native GPT-6.2 Astra, r94_referee, separate from both proof authors.
Human operator Renko6626, Issue #300 / PR #303. **Verdict: PASS at the stated
restricted scope**, not human review, a full formalization or a scoring recommendation.

Frozen proof objects independently read and hashed:

* rectangle_score.md: Git blob f3ac4f5d1db34a08859dbccf9ab7d950683a7710;
* actual_reflected_strip_moments.md: Git blob cf11ba11c3c2b4897555913fa5e36de0b4096aee,
  SHA-256 eedae18afd2bb8a11aa2e9d39ab94090719768114b6f24da8c51afbce9024950.

I separately read the pinned unprojected source transfer (19)–(23),
75324f1cb1179284b54652d2eb2dc8f16e2087a5, the AP-reflection cut
be98d82487246de323997d672db2f502a037ea08, and R78/R84/R92/R93 inputs at
54affc94e0b621373a2495bf75c22a664a1f3655, including R93
89cdafc80345be75b1e5966966580494d0f60562,
f1fc03c62838a9a1bc052727acfc0063f7b51858,
97e38095f5fa689a67004e551421ca3c2316e42f,
5dd4b890586ef7ab12490d453d8ca84d82b9bcb2.

**Growing rectangle dictionary.** In the uniquely lifted local chart, two
parallel unit links at transverse displacement l>=2 cannot lie on the same
rail or opposite length-l' rails (their transverse displacements are 0 or
1). They determine the whole strip, not merely its plane. For the crucial
elementary block, an outgoing horizontal and vertical link force the
southwest turn. Shifting the horizontal link one step along its own
direction while leaving the vertical one at x forces a horizontal span
>=2 and its left unit side at x. The other shift forces the vertical family
instead. No strip anchored a step to the side survives these conditions,
also across a chart seam when N>4L+8. Tangents transported along the first
link are frozen at the history, so sliding a single insertion one place in
the product is an exact equality of mixed derivatives, even on reversal.
The three corresponding blocks have bounded overlap independent of L;
field-dependent color orthogonal frames preserve their HS norm. The sign
is -c_R/4 for each paired orthonormal color direction.

A shape of length l contributes O(l) incident translates per link;
each contributes O(l/sqrt(beta)) in every fixed required gradient moment,
and at most O(l) bounded entries in a Hessian row. Cauchy over the
O(1)-per-length orientations gives the displayed L^(5/2) factor before
squaring. The correlated random drift really is evaluated in grad A:
R93's h in L^(4/3) pairs with |grad A|² in L^4; the Wilson negative part
uses the elementary sqrt(I_p), not the long-loop deficit in its place.
The normalized negative budget L^5 beta^-1/2 sqrt(log beta)=o(1) at eta<1/10.
The resulting symbol lower bound is independent of lattice momentum and
roster size and concerns only a static Gram. On [g,u], Chebyshev's residual
is at most 2 exp(-2J sqrt(g/u)); 2p-Gp²=(1-r_J²)/G, so PSD order
is preserved despite nonmonotonicity in J. Kernel support follows from
polynomial degree, and averaging the modewise error before estimating
avoids a V factor. Conditional IBP only needs the derivative links active,
not every link read by the drift. The physical addback has cost a²D^8 times
site variances to the indicated square-root powers, not a gain on its
orthogonal complement.

**Reflected-strip estimate.** The published native reflection statement
for individually neutral insertions strictly to one side does *not* cover
this mark. I checked the fresh two-half construction: temporal gauge away
from the remote seam makes the parallel-transported links ordinary
same-orientation spatial matrices. Each real component half-kernel has
both its genuine shared U(0) dependence and the ordered finite Fock T
kernels; reversing it gives its adjoint, not a second independent sample
at U(0). Only the summed color contraction represents the original
gauge-invariant spectator. The residual temporal holonomy acts at the
unmarked remote seam and yields P in Tr(P A A*); if a whole unmarked
bond remains, P commutes with positive T, yielding the same conclusion
with the two T^(1/2) factors. No insertion of P at the colored mark,
no cancellation of a charged-sector partition, and no positive density
for the original Pfaffian is required. The parity alternatives are for
the sewing identity. The R78/R84/R93 quantitative conclusions retain
their compatible physical calendars; this review does not extend their
native parameter hypotheses to new odd-period trajectories.

The Mazur inequality reduces to the two collinear endpoint cases by
convexity; its use is pointwise only after moving to the positive compressed
law. The reflected contraction is bounded at all lengths, so the one-step
sp error accumulates at most polynomially under dyadic doubling. Distinct
dyadic lengths sum geometrically in Lp. This obtains the p=6 endpoint
5/6 (the illustrative R93 exponent was 6/7; varying its finite higher
moment approaches 5/6 from above). It is *not* diffusive Lp growth for
p>2. Replacing 12/7 by 5/3 in the R93 localized squared mismatch gives
11/3 in A_t, checked including the normalized window sum, the same-history
Holder exponents (3,3/2), and the dyadic split at t². The two optimizations,
uniform beta^-8/15 L1, beta^-9/17 L^(3/2), limiting variance exponent
35/34 minus arbitrary epsilon, and selected/averaged M=O(beta^7/15)
are consistent. Integrate the original pressure difference before choosing
a mass; no bound on arbitrary fixed or tuned mass is inferred. The
power advantage over R93 does not control fixed physical separation.

**Independent finite replay.** Executed both scripts with python3 -I -B,
and both files with Lean 4.36 via lake env lean -t0 -DwarningAsError=true
in the existing audit toolchain, exit zero. Script blobs at replay:
9bbe54a0e43b66ec31d8201a375d86870498fb04 (rectangle);
f2938d157d1d64ba6c6a7e3f8aa6c11fc74b5a83 (strip).
Rectangle: 228 4D incidence/union groups; 38 wrap/negative-control
groups; 648 rational SU(2) mixed entries; 21 noncommuting projection/support
iterations; 257 length/exponent checks. Strip: 15,625 p=6 vector pairs,
18 projected-seam transfer checks, 11 exponent checks. Lean blobs
70798710801fbdd6d7cddc05424d50f359ff7632 (13 helpers) and
7355b0c100440275d9eff0dbceb1a1c89e24c0d1 (6 helpers) printed only
propext, Quot.sound and/or Classical.choice, no sorryAx. These are checks
of finite identities, not a formalization of the uniform analytic proof.

**Boundary of acceptance.** Finite and polylog-scale estimates for the
actual Wilson route. No D06/D10 closure, capture fraction for the
far mass mark, physical transfer gap, tuned source hierarchy, new G
entry, personal credit or score change.

**Frozen combined addendum: PASS.** I additionally read
actual_rectangle_score_combined.md, blob ccadd663667d057408b3d4043803156eb5d05bc0,
SHA-256 40d433e7b9427f40cace3a9bf66cf4cc83be6d0cc7c8c05a106054c2d691089a.
The fundamental matrix is in a real Euclidean space of dimension eight;
multiplication by two endpoint SU(2) transformations preserves the real
Frobenius form. The half-kernel proof applies to real and imaginary
components without requiring a charged matter field or an interior
physical projection. ||I-U_p||_HS²=4I_p. Applying the new length moment
in L^(2p) and Cauchy in the shape amplitudes gives exactly the power
5/2-1/(2p) of L in the gradient. The Wilson lower budget uses p conjugate
to a fixed large Q, while the correlated fermion cost uses p=Q and the
normalized counting/field L1-L2 interpolation with weight 2/Q on L2.
They are different Holder splits applied to the same law and roster.
For fixed eta<1/8 choose Q>2 sufficiently large; the Wilson exponent
eta(4+1/Q)-1/2 and the fermion exponent eta(5-1/Q)-1+2/Q are both
strictly negative, even after the displayed logarithm. I verified the
concrete eta=3/25, Q=8 gives 99/200<1/2 and 117/200<3/4.
No endpoint eta=1/8 or Q-uniform statement is implied. The positive floor
and CL^5 upper thus retain the same screening proof. I reran the amended
ReflectedStripAlgebra.lean blob a30f62d3288feeb3b7ade20b3e597df77926ff39
under the same strict command: seven helpers (now 20 total), no sorryAx,
exit zero. All earlier analytic and scope qualifications remain.
