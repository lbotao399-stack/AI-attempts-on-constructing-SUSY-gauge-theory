# Distinct review of the complete theta Ward interface

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_scope_35`.  
Author reviewed: `/root`, ChatGPT, GPT-6 Astra Pro.

**Decision: accept the stated finite-regulator distributional identity
and its explicitly bounded scope.** No critical-domain estimate,
nonzero-theta positive-transfer theorem, continuum identification or
completion score follows from this review.

The reviewed proof is `original_theta_ward_interfaces.md`, SHA256
`49e84c961f77c38681fea86f5fe0c51866e18b3fca52032838cbe0a514533cd9`,
against input `441e3e58991506885146b25f1708432528c0c093`. I read its
complete original current/action input, original axial-law input and
the relevant full-defect/strip input. I independently fetched all
three immutable GitHub source blobs and checked their matches. Their
exact identifiers and local hashes are recorded in the snapshot.

I authored the separate current-specific parity and determinant
transport note. During this turn I alerted the coordinator that an
integer-charge phase requires distributional boundary contributions.
That observation and two disclosed review corrections do not make
this a blind review. I did not author the proof reviewed here. This
is a separate internal AI review, not external human refereeing or
formal proof verification.

## 1. The actual gauge-dependent tangent is retained

The original source's equation(15) has an odd tangent with both
Majorana endpoints and the full adjoint transport. Its equation(16)
proves the sum of its Haar derivatives vanishes for each link; the
fermion shift is independent of the fermions. Thus the divergence-free
premise used by the new note is an established identity on the full
thermal field space. It is not an assumed cancellation of a physical
Pfaffian derivative.

For the distributional phase derivative paired with the smooth
coefficient of the tangent times the complete source density,
integration by parts differentiates that tangent too. The resulting
sum of Haar-tangent derivatives is exactly the original zero
divergence. The proof does not treat the transported tangent as gauge
independent. All remaining gauge and Majorana source derivatives are
the original graded ones.

## 2. The distribution and local jump have their stated scope

The complete angle phase is bounded at fixed finite complex theta;
its Haar derivative is well defined on smooth test coefficients by
the displayed distributional definition. A finite Grassmann polynomial
is handled coefficient by coefficient. No physical or diagnostic
inverse is introduced into a source coefficient.

Local constancy of every index where all diagnostic kernels are
invertible puts the distributional support in the union of their
singular sets. Haar measure zero of that union does not make a
distribution supported there vanish. The regular-patch jump is the
finite difference of the two phases, with its exact oriented normal
component and the surface measure normalized consistently with
probability Haar volume.

At singular intersections or degenerate crossings, the proof retains
the general distribution definition. It does not dismiss those
strata by an unproved codimension argument. It also does not multiply
a discontinuous phase value by a supposed derivative of Q in place
of the finite jump. Both restrictions are necessary.

The circle calculation keeps the seam as well as the interior jump.
Its two integrals are exactly `2-2 exp(i theta)` and
`2 exp(i theta)-2`. Their cancellation checks the omitted-boundary
error analytically. No numerical program is needed for this evaluated
identity, and none is reported as executed.

## 3. Graded signs and the current normalization are correct

The odd link tangent remains to the left of the even phase
distribution. Expanding the variation of the phase times the even
Boltzmann density times the ordered insertion gives

\[
 \langle Q_\xi O\rangle_\theta
 =\langle(Q_\xi S_{\rm total})O\rangle_\theta
  -Z_\theta^{-1}\int e^{-S_{\rm total}}
       (Q_\xi e^{i\theta Q})O.
\]

The minus sign is the result of moving the new phase term to the
other side; no interchange of two odd factors is made. Substituting
the original action variation, with its exact factor one over g,
then yields the plus-g boundary term in the current equation. I
checked these signs against original equations(20) and(21).

The antiperiodic spinor parameter, seam summation by parts, full
point-split cubic defect and all source contacts remain. The boundary
functional can survive when an ordinary separated contact vanishes.
Consequently the original two scalar Ward relations cannot be imported
unchanged at general theta. The note correctly preserves the geometric
current definitions while withholding that unsupported dynamical
identity.

## 4. All-order phase response and original limits are preserved

Bounded integer Q permits every theta derivative of the phase as a
bounded-function family at finite regulator. Haar differentiation
therefore commutes with theta differentiation in the distribution
topology, giving the displayed full charge-power insertion. A phase
at any integer multiple of two pi is identically one, so its complete
distributional derivative vanishes and the old Ward identity is
recovered exactly.

The old positive four-step strip argument is not assumed to factor
the new global theta weight. Its positive-transfer Wronskian results
retain their theta-zero scope. Diagnostic kernel singularity also is
not identified with a physical Majorana kernel, so no physical
source-saturation argument deletes its interface contribution.

## 5. Axial and complex-coupling statements are correctly qualified

The axial transformation's finite determinant is one. Its kinetic
part anticommutes with chirality while the full Wilson term and mass
commute with it. The entire transformed Wilson term is therefore
present in the exact cosine/sine formula. Multiplication by the theta
phase, which has no Majorana dependence, leaves this finite identity
valid with every rotated source. It does not turn the raw Wilson
Jacobian into a continuum anomalous phase.

The reviewed correction limits the parity-based allowed-channel
statement to generic real theta outside integer multiples of pi.
At theta equal to pi the integer-charge phase is parity invariant,
so an unrestricted statement covering all nonzero theta would have
been inaccurate. The current version does not assert that a second
independent pseudoscalar tuning is proved necessary.

The complex coupling equations give exactly

\[
 \tau=\theta/(2\pi)+i\pi\beta,
 \qquad e^{2\pi i\tau}=e^{i\theta-2\pi^2\beta},
\]

and the real physical action depends on the displayed two
combinations of tau and its conjugate. Complex beta variation and
theta variation insert distinct gauge functions. No holomorphy of
the complete physical cutoff functional in tau alone is claimed.

## 6. Review boundary

This accepts a full finite-source interface and identifies a genuine
additional term that the nonperturbative theta construction must
control. It does not bound that term uniformly, establish critical
mass tuning, match the integer diagnostic to the interacting
continuum topological angle, or award B08 credit. The separate charge
construction and its symmetry claims require their own review.

The complete theta-zero scoring assessment remains historical evidence
for that original density; the changed density has its own explicit
new hypotheses. No field, spinor row, source degree, independent
history or zero-mode coefficient has been discarded in the accepted
identity.
