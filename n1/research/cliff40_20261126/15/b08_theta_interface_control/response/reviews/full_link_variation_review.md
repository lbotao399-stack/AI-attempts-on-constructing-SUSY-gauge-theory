# Distinct analytic review of the complete link variation theorem

27 November 2026, America/Los_Angeles.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/theta_response.
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root/theta_lattice.
Human operator: Li Botao.
Input: 9b4dac37de58729ce0734963ab47e287e1cfee33.

**Decision: accept the stated finite-regulator variation and measure
bounds.** The complete diagnostic index has bounded essential variation
along every full link circle, and its phase derivative is a finite
measure in the original Haar normalization. The proof also establishes
the full physical source coefficient's link-frequency bound. It
establishes no critical mass, interacting continuum limit or score.

The reviewed file is
../../interface/full_link_theta_variation.md,
19131 bytes, SHA256
48cd8a44717a332ab94c3c0b9bbfb74e708f4931595619cd9335bc49bc6d30c9.
The snapshot records this file and all three imported source pins.
I independently fetched each imported source from the actual input
commit and checked its declared blob against the local source bytes.

I authored the companion weighted and normalized source estimate,
which uses this theorem. During the work I discussed the original
generator sign and the physical source-frequency bound with the
author. I also reported three escaped-text formatting errors, corrected
before this reviewed version. This is a distinct disclosed internal
AI review, not a blind review, external human refereeing or formal
verification. I did not author the determinant-multiplicity, median
variation or Haar-measure proof reviewed here.

## 1. Complete determinant and source frequency bounds

The diagnostic hopping matrix changes only in the two actual directed
Wilson hops associated with the varied link. In each hop, both color
frequency coefficients have rank one, and the full spin matrix has
rank two. Thus each frequency coefficient of the complete diagnostic
kernel has rank at most four.

Multilinearity of the full determinant then bounds its Fourier
frequencies by -4 and 4. A determinant contribution selecting more
than four columns from either nonconstant coefficient is zero because
those columns are dependent. Multiplication by the fourth power of
the circle coordinate produces a polynomial of degree at most eight.
Unless it vanishes identically, the total circle-zero multiplicity
is consequently at most eight. The seam is counted once.

The same calculation is valid when endpoints coincide: the sum of
the two rank bounds remains an upper bound. No generic rank or
nonzero determinant assumption is hidden in that step.

For the full physical adjoint matrix, the two transverse color
frequencies are 2 and -2 and each has rank one. Their complete
Dirac coefficients again have rank at most four. Its determinant
therefore has frequencies between -8 and 8. The exact Pfaffian
square identity bounds the physical Pfaffian between -4 and 4;
the extreme coefficient of a nonzero square cannot cancel.
All original entries have even frequencies, so the Pfaffian does too.

Each complementary source Pfaffian satisfies the same statement:
taking the corresponding coefficient minor cannot increase the ranks
of its frequency matrices. Its determinant is still the square of
that full complementary Pfaffian. The empty complementary Pfaffian
is one. Thus every coefficient of the complete source polynomial,
including saturation, is retained. The argument never replaces the
physical integral by a smaller field problem.

## 2. Multiple zeros and degenerate fibers

At a finite determinant zero, only the eigenvalues in the complete
kernel can change sign. Each actual sign change alters minus half
the sign trace by one, so the absolute index jump is bounded by the
kernel dimension.

The kernel dimension is at most the vanishing order of the full
determinant: after a constant invertible change of its full column
basis, each kernel column vanishes at the crossing. Analyticity
factors one local parameter from each such column. All columns
and rows remain in the determinant. Therefore tangencies,
multiple eigenvalues and simultaneous crossings satisfy the same
bound, without a simple-crossing hypothesis.

Summing these multiplicities gives essential circle variation at
most eight for each diagnostic. If a diagnostic determinant is
identically zero on the orbit, the declared diagnostic equals zero
everywhere on that orbit and has zero variation. This is a direct
treatment of the degenerate fiber.

The distinction between essential and pointwise variation is correct.
The assigned zero at an isolated kernel crossing can create a point
spike, which does not enter the distributional derivative. The proof
keeps the assigned configuration value and does not claim the same
bound for a pointwise variation convention that counts the spike.

## 3. The declared sixteen-index charge

The declared odd integer rule is exactly the median of the sixteen
indices together with a seventeenth zero. This equality holds also
when middle values coincide or equal zero.

An ordered median is one-Lipschitz in the maximum coordinate
distance. Applying this to the two one-sided charge vectors and
then summing over the finite union of crossings gives

\[
 \operatorname{Var}^{\rm ess}_s Q
 \le\sum_{\sigma}\operatorname{Var}^{\rm ess}_s q_\sigma
 \le16\cdot8=128.
\]

For each consecutive integer phase difference,

\[
 |e^{i\theta(k+1)}-e^{i\theta k}|
 \le2|\sin(\theta/2)|
      e^{(4N^4-1/2)|\operatorname{Im}\theta|}.
\]

Telescoping through every integer in an arbitrary charge jump,
rather than assuming jumps of magnitude one, proves the claimed
phase variation bound. It preserves exact zeros at theta in
\(2\pi\mathbb Z\).

## 4. The original sign, normalized Haar measure and weights

The source fixes \(T_a=-i\sigma_a/2\). Hence along
\(U_e(s)=e^{is\sigma_a}U_e\), the exact relation is
\(\partial_s=-2X_{e,a}\). Averaging the original distributional
pairing over the probability circle and integrating by parts
therefore produces the negative sign and factor \(1/(4\pi)\)
in equation (17) of the proof.

This is the original full Haar integral averaged along its own
orbits. It does not introduce a different ensemble. It yields

\[
 \|X_{e,a}Q\|_{\rm TV}\le32/\pi,\qquad
 \|X_{e,a}e^{i\theta Q}\|_{\rm TV}
 \le(64/\pi)|\sin(\theta/2)|
       e^{(4N^4-1/2)|\operatorname{Im}\theta|}.
\]

The bound on smooth tests extends by their uniform density to
continuous tests and hence to a finite complex Radon measure.
The Stieltjes expression needs no measurable enumeration of
roots: its value on a smooth test is already the measurable
orbit integral in the preceding line.

The weighted inequality (18) follows by applying the same orbit
bound to the test times the weight and using measure duality.
For a merely continuous nonnegative weight the extension follows
by uniform approximation; compactness controls the orbit supremum.
Its right side genuinely remains an orbit supremum. Replacing
that supremum by a partition average requires the companion
weighted estimate, and this theorem does not assume it.

The sum over all \(4N^4\) links and three colors has the declared
factor \(12N^4\). No local-to-global factor is silently discarded.
The result controls directional masses, not a renormalized
continuum defect.

## 5. All theta derivatives and retained boundaries

Each charge-level indicator has variation bounded by the
corresponding absolute integer jumps. Its directional derivative
is a finite measure. The finite integer Fourier representation
then proves entire dependence on theta in the finite-measure norm.

The identity
\[
 \partial_\theta^kX_{e,a}e^{i\theta Q}
       =X_{e,a}[(iQ)^ke^{i\theta Q}]
\]
is therefore valid as an equality of measures. The all-order bound
uses the exact polynomial difference estimate on the whole real
interval between consecutive integer charges and the retained
finite phase jump. Its \(k\ge1\) term correctly survives at
integer multiples of \(2\pi\).

The proof does not multiply an interface measure by arbitrary
assigned singular-set values of Q, discard the interface because
it is Haar-null, or identify a diagnostic zero with a physical
Majorana zero. Its full Ward expression retains the original
odd tangent, bare coupling, source order, contacts and thermal seam.

## 6. Verification and acceptance boundary

This review is of the arbitrary-volume analytic proof. I did not
execute the companion finite verifier and do not add its fixture
positions to any verification count. A separate program review
and replay must retain that program's actual finite scope.

The new theorem provides an explicit finite measure and complete
source frequency control. Weighted normalized physical estimates
require the companion source proof and actual parameter domain.
An absolute current determinant anchor, critical trajectory,
renormalized hierarchy norm, continuum theta identification and
milestone acceptance remain separate obligations.
