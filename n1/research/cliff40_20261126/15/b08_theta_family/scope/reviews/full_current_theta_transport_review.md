# Separate analytic review of the full-current theta transport

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/theta_response`.  
Author reviewed: `/root/b08_scope_35`. Input branch head:
`441e3e58991506885146b25f1708432528c0c093`.

**Decision: accept the stated bounded theorem. No score increment is
supported by this theorem.** The original determinant margin remains an
input to its angle-transport conclusion. The review applies to
[`full_current_theta_transport.md`](../full_current_theta_transport.md),
SHA256 `99e4298fe53547b666c39f0f88f6febc4b2170e5a277ace521106999a9ad1af5`.

This is a distinct internal AI analytic review, not external human review
or formal verification. I authored the separate joint vacuum/source-domain
theorem in this packet. I did not author this current-transport theorem.
The agents exchanged the parity convention before review. During review
the root agent and I both identified the need for an interior base mass
in the local-root claim; I additionally requested the distinction between
real-angle cap retention and the complex analytic branch. The reviewed
text includes those corrections. This is therefore not described as a
blind review.

## 1. Original sources and the exact parity calculation

I read the entire theorem, the original PR75 condition, and the fixed-
background reality argument in the pinned coupled-response source. I
also inspected the compact-root theorem and its review at their stated
ordered-limit scope. The first three source blobs were independently
fetched through the GitHub connector in this review and matched the
declared immutable blobs; the snapshot records their pins.

The original source definitions are retained: the full curvature-gluino
probe, both original scalar contractions, the original temporal currents,
all electric and magnetic clovers, and the factor one in the Ward mass.
Under spatial inversion the physical lift is `i gamma_0`. Its full
Majorana pairing is preserved because

\[
 (i\gamma_0)^TC(i\gamma_0)=C,
 \qquad\det(i\gamma_0)=1.
\]

The complete site permutation has even block dimension twelve. Time and
the thermal seam stay fixed. Conjugating the full curvature Clifford
matrix, followed by this lift on the gluino, gives `i gamma_0` for each
of the three original sources. The complete two-source matrix therefore
changes to `-gamma_0 G gamma_0^T`. Direct cyclicity of the two stated
spin traces proves that both original scalar contractions are invariant.
The time difference and full spatial sum preserve the calculation.
No spinor row or curvature plane is discarded.

The original `C gamma_5` reality transformation fixes every gauge link.
The source's proof is polynomial before Haar integration, so it indeed
proves real fixed-background scalar densities, including physical kernel
strata. Pairing the parity-related configurations then changes the theta
phase into its cosine. This establishes evenness and reality of precisely
the vacuum and the six declared readouts. It does not establish that all
source coefficients are parity even or that the full nonzero-angle
functional is positive. The theorem states these distinctions correctly.

## 2. Independent integrations and normalization

The determinant and numerator are products of separately integrated full
amplitudes. The exact phase is consequently

\[
 e^{i\theta[Q(U)+Q(V)]},\qquad |Q(U)+Q(V)|\le8N^4.
\]

Fubini applies to these finite complex measures. Simultaneous parity of
both independent histories gives their cosine representation. The stated
total-variation bounds follow from the full exponential series, with the
correct `4N^4` single-history and `8N^4` two-history factors. They retain
all physical signs and do not replace the physical density by its modulus.

Differentiating `hat delta / Z^2` twice at the even base produces exactly
the two terms in equation (22), including the coefficient two multiplying
the vacuum normalization derivative. Differentiating the original quotient
`P / hat delta` cancels the common partition and gives equation (23), with
the charge-sum square still inside both independent integrations. The
higher normalized-source recurrence keeps every binomial term. These
formulas include complete marked sources and contacts.

## 3. What the lower bound proves

Under the two stated half-size perturbation conditions, the vacuum obeys
`Z(0)/2 <= |Z(theta)| <= 3 Z(0)/2`, and the unnormalized determinant has
modulus at least half its original modulus. Therefore

\[
 \frac{Z(0)^2|\delta(0)|/2}{[3Z(0)/2]^2}
   =\frac29|\delta(0)|.
\]

The inverse-hyperbolic-cosine radius in equation (28) solves those exact
conditions. Both its denominators are strictly positive under the declared
premise. The Cauchy estimate for a general source uses the full exponential
bound, so it does not improperly assume that source is even.

This is a valid propagation theorem from an existing nonzero determinant.
It does not supply its absolute scale, identify a tuning interval, or give
a trajectory-uniform radius without those inputs. In particular it does
not close B08.2.2 or supply the simultaneous tuning in B08.3.

## 4. Local roots and the repaired boundary statement

At a simple numerator zero with nonzero determinant, analytic implicit
continuation applies. The reviewed statement now requires a real base
strictly inside the cap. Reality and uniqueness retain the real mass in
the cap for sufficiently small real theta, while complex theta gives a
branch in a complex neighborhood. Evenness sets its first angle derivative
to zero. The second derivative in equation (30) is the exact implicit
derivative, with its numerator carrying both independent histories.

The imported compact-root result supplies such a base only for each
sufficiently large fixed period followed by sufficiently small coupling
depending on that period. The new corollary preserves that quantifier.
Neither the prescribed simultaneous running sequence nor the full
nonzero-theta soft-mass interpretation is asserted. The latter also needs
the changed Ward defect and all allowed mixing channels.

## 5. Verification boundary

This review is analytic. I did not add a finite checker that merely
repeats the displayed scalar differentiation. The source pins, exact
reviewed text, and scope qualifications were checked directly. The charge
construction is a separate premise with its own review; this review uses
its explicit bounded integer and parity properties. It does not certify
rough-field locality, interacting continuum matching, the topological
interface derivative, a mass gap, or any unproved original B08 gate.
