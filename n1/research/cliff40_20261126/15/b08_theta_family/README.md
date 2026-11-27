# B08 continuation: the vacuum angle and every original source coefficient

27 November 2026, America/Los_Angeles.
Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Input: PR166 at441e3e58991506885146b25f1708432528c0c093.

**New finite-regulator results are proved and separately reviewed.
The requested40.35 is not established. The accepted theta-zero Wilson
score remains403/10=40.3 under map1.2.0.**
The theta-dependent extension has the precise scope below; the existing
score is not transferred to a general-theta construction.

## 1. The lattice now has an explicit vacuum-angle parameter

The user's convention gives

\[
 \tau=\frac{\theta}{2\pi}+\frac{4\pi i}{g^2}
      =\frac{\theta}{2\pi}+i\pi\beta,\qquad
 \beta=\frac4{g^2},\qquad
 e^{2\pi i\tau}=e^{-8\pi^2/g^2+i\theta}.
\]

The original complete gauge and Majorana weight is multiplied by
\(e^{i\theta Q(U)}\), with the integer gauge observable defined in
[the charge theorem](theta/integer_theta_extension.md).
The physical adjoint Wilson matrix and its thermal spin structure
are unchanged. All compact links and every original source
coefficient remain.

The charge uses the complete indices of sixteen auxiliary fundamental
Wilson kernels and the explicit odd integer rule on their middle
values. It obeys

\[
 Q(U)\in\mathbb Z,\quad |Q(U)|\le4N^4,\quad
 Q(U^{\rm parity})=-Q(U),
\]

and is invariant under every flat center transformation. The auxiliary
probe matrices are functions of the existing links, not new dynamical
fermions. Their singular-set convention and their behavior on rough
links are specified in the theorem.

Writing \(\eta\) for the original full Grassmann source, the complete
unnormalized functional has the exact finite Fourier identity

\[
 Z_N(m,\beta,\theta;\eta)
  =\sum_{q=-4N^4}^{4N^4}e^{iq\theta}Z_{N,q}(m,\beta;\eta),
 \qquad Z_N(\theta+2\pi;\eta)=Z_N(\theta;\eta).
\]

Every sector is in the sum. Its theta-zero value is exactly the
previous functional. The cited Adams theorem gives exact charge
matching for each fixed smooth continuum connection along the admitted
nested refinements, below its background-dependent cutoff threshold.
Interacting rough-field universality is a remaining theorem.

The former complex-beta continuation did not insert this phase.
The original indexed current readouts \(\tau_1,\tau_2\) retain their
existing meaning and are distinct from the user's coupling \(\tau\).

## 2. A polynomial domain for the entire finite source hierarchy

Assume the original thermal Wilson hypotheses

\[
 \beta\ge4,\qquad3\mid N,\qquad N\ge36,\qquad t=N/3,
 \qquad-\frac1{12N^4}\le m\le\frac1{2592}.
\]

Let \(z,w\) be the complex increments of the original mass and beta.
The new [complete source theorem](response/joint_theta_full_source_domain.md)
proves the common closed domain

\[
\boxed{
 |z|\le\frac1{769N^4},\qquad
 |w|\le\frac1{32768N^4},\qquad
 |\theta|\le\frac1{16N^4}.
}
\]

Throughout it,

\[
\boxed{
 \left|\frac{Z(m+z,\beta+w,\theta)}{Z(m,\beta,0)}-1\right|
       \le\frac{721}{1575},\qquad
 |Z(m+z,\beta+w,\theta)|
       \ge\frac{854}{1575}Z(m,\beta,0).
}
\]

For source degree \(2k\), every ordered normalized coefficient in the
original unit site-spin-color basis is bounded by

\[
 80\left(\frac{6N^4}{1+m}\right)^k,\qquad0\le k\le6N^4.
\]

For nonnegative derivative orders \(p,q,r\), its complete mixed mass,
beta and theta derivative at the real base is bounded by

\[
\boxed{
 80\,p!q!r!\,7^k769^p32768^q16^r
             N^{4(k+p+q+r)} .
}
\]

This is simultaneous coefficientwise control of the whole finite
source polynomial, including saturated coefficients when a background
vacuum Pfaffian vanishes. It keeps all normalization derivatives and
allows bounded gauge spectators depending on the complete spacetime
history. It is not a uniform renormalized norm after summing all source
degrees and positions.

The proof first establishes nonnegative mass coefficients of the
oriented physical Pfaffian. A complete singular-value comparison then
bounds every complementary source Pfaffian by a shifted positive-mass
vacuum Pfaffian, without a physical inverse. Exact parity gives the
cosine estimate that controls the theta phase.

The general theorem also covers the full original signed cap with
the explicit theta radius

\[
 \frac1{8N^4}
       \left(\frac{1+m}{1+|m|}\right)^{3N^4}.
\]

The simple interval above is a convenient uniform corollary.
Other fixed multiples of \(N^{-4}\) are covered with the stated
mass-dependent constants. No proof places the actual running-family
tuned mass inside one of these polynomial-price intervals.

## 3. The full Ward identity acquires a charge-interface term

The integer charge is locally constant away from its diagnostic
crossings. Its phase nevertheless has a distributional gauge
derivative at charge jumps. On a regular interface from charge
\(q_-\) to \(q_+\), that derivative contains exactly

\[
 \left(e^{i\theta q_+}-e^{i\theta q_-}\right)
                n_{e,a}\,\delta_{\rm surface}.
\]

The [full Ward calculation](ward/original_theta_ward_interfaces.md)
defines the derivative with the original Haar normalization and keeps
the entire distribution, including degenerate crossings. It proves
the complete original supersymmetry/source identity with this extra
functional and its exact sign. The old cubic defect, source contacts,
spinor rows and temporal seam remain.

At theta zero the extra term vanishes and the published identity is
recovered. Its value at generic theta has not been bounded sufficiently
for supersymmetry restoration or mass tuning. A zero derivative almost
everywhere cannot replace this distributional derivative. The
original Wilson axial breaking is also retained; a probe index is
not a new physical chiral Jacobian.

## 4. Original current responses and a conditional determinant margin

The [complete current theorem](scope/full_current_theta_transport.md)
proves that the partition and all six original current readouts are
even in theta and real at real parameters. Its proof uses the full
Majorana parity lift \(i\gamma_0\) and the original fixed-background
reality identity; it does not import positive transfer at theta
different from zero.

The determinant retains two independent complete histories. Its phase
is \(e^{i\theta[Q(U)+Q(V)]}\), with total charge bounded by \(8N^4\).
The theorem gives exact all-order charge responses, normalization
terms and an explicit transport disk on which a supplied original
determinant margin satisfies

\[
 |\delta(\theta)|\ge\frac29|\delta(0)|,
 \qquad \delta=c_1\tau_2-c_2\tau_1.
\]

The disk depends on the physical absolute margin at theta zero.
It does not supply that margin. The known simple fixed-period
weak-coupling zeros also have local even analytic continuations of
their six-readout quotient, with the full second derivative computed.
Their original fixed-period quantifier does not establish the required
running sequence or the renormalized soft-mass identification at theta.

## 5. Verification and acceptance

The frozen finite program passed **52 declared exact checks** in its
author run and a separate read-only replay. Its checks retain all2048
even source coefficients of a complete twelve-row Majorana fixture,
all2048 complementary-source inequalities in a complex nonnormal
fixture, and saturated physical zero-mode coefficients. Its complete
rational-link \(2^4\) calculation gives

\[
 Q_{\rm clover}=-\frac9{128\pi^2},
 \qquad0<\frac9{128\pi^2}<\frac1{128}<1,
\]

demonstrating why an ordinary finite-cutoff clover charge does not
give an exactly two-pi-periodic weight.
The one-cell probe indices in the checked compact fixture are all
zero; the certificate records that limitation. Finite checks do not
certify a continuum or critical-domain theorem.

Separate internal AI reviews:

- [Charge construction](theta/reviews/charge_review.md), by /root/theta_response.
- [Complete source domain](response/reviews/full_source_theta_review.md), by /root.
- [Full current response](scope/reviews/full_current_theta_transport_review.md), by /root/theta_response.
- [Ward interfaces](ward/reviews/theta_ward_interface_review.md), by /root/b08_scope_35.
- [Finite verifier and replay](reviews/finite_verifier_review.md), by /root.
- [Scoring and theta scope](scope/score_and_theta_scope.md) and
  [packet acceptance](reviews/packet_scope_review.md).

The [verification manifest](verification_manifest.json) records the
exact proof, source and review bytes. Reviews are attributed internal
AI work, not external human refereeing or formal proof verification.

## 6. Remaining physical estimate

Original B08 still needs an absolute Ward determinant scale and the
required same-law source/numerator control on the actual tuning
domain, followed by the prescribed mass residual and compatible
interacting trajectory. The theta extension additionally requires
control of its complete charge-interface Ward contribution and
matching to the intended interacting continuum functional.

The exact requested increase is

\[
 \frac{807}{20}-\frac{403}{10}=\frac1{20}.
\]

No new complete original acceptance statement supplies that credit.
All original criteria, weights, route states and prior evidence are
preserved. The new results are evidence; map1.2.0 and the accepted
theta-zero scores25,26,403/10 remain unchanged. The general-theta
family has no newly assigned construction score.
