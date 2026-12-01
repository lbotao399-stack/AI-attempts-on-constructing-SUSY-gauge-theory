# Independent AI review: complete Majorana kernel derivative

26 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/repo_audit`.
Author reviewed: distinct agent `/root/ward_audit`; the simultaneous
scalar-direction extension is attributed to the coordinating root.
This is a distinct-agent internal AI review, not external human
refereeing or formal verification.

## Verdict and exact scope

**Accepted at the stated bounded kernel scope.** The final
[kernel_derivative_bound.md](kernel_derivative_bound.md), SHA-256
`46614d3d914f661eaa646665ef7c74eed44030ea10e27046e1ea2280788b5d17`,
proves the kernel derivative constants \(16\) and \(128\) in the complete
C10 norm at \(h=2\), and in the W5 complete coefficient-value norm at
either \(h=1\) or \(h=2\).
The odd-contact constant \(66+960g^2\) is proved in C10 only, under the
stated hypotheses.

The first two constants bound derivatives of the actual fermionic
kernel operator, with the fine polynomial frozen when differentiating
the kernel. The last constant bounds the full kernel contact of the
original rescaled odd variation against the displayed cellwise test
budget. All Majorana variables, source contacts, scalar coefficients,
and higher degrees remain.

This acceptance does not extend to a derivative of the physical
conditional gauge law, a full rooted connected-activity estimate, a small
total supersymmetry defect, or an interacting multiscale induction.

## Independent analytic checks

### 1. Direction and the denominator

The source direction is exactly
\(U_e\mapsto e^{tT_a}U_e\), \(T_a=-i\sigma_a/2\);
the adjoint generator has norm one. Each forest path contains any
specified link at most once. The complete row weights give
\(\sqrt{81}/9=1\), so both bounds in equation (5) hold for every
real compact background.

Complex adjoint transport remains orthogonal with respect to transpose.
Hence \(Q(t)Q(t)^T=1\), including every cell. Conjugate transpose is
not substituted on this complex disc. Spin independence also preserves
the charge identity.

The pushforward of the fine contact reference therefore retains covariance
\[
\frac13 Q(t)\frac{C^{-1}}2Q(t)^T+\frac{C^{-1}}3
=\frac{C^{-1}}2.
\]
Its coarse scalar factor is exactly the fixed normalized contact
reference in equation (3). There is no new physical Pfaffian denominator.
The conditional fine covariance and mean are exactly
\[
\left(\frac12-\frac16Q(t)^TQ(t)\right)C^{-1},
\qquad \frac{Q(t)^T}{\sqrt3}.
\]
This establishes the direction of the relative-density operator and
retains its Gaussian contacts before estimating anything.

### 2. Holomorphic radius and every Grassmann degree

The covariance perturbation bound follows from
\[
\|Q(t)^TQ(t)-Q(0)^TQ(0)\|
\le(e^r-1)(e^r+1)=e^{2r}-1.
\]
At \(r=1/16\), the strict series inequality
\(e^r<1/(1-r)=16/15\) gives
\[
\frac{2+(16/15)^2}{6}=\frac{353}{675}<\frac9{16},
\qquad
\frac76\frac{16}{15}+\frac34=\frac{359}{180}<2.
\]
The complete C10 Gaussian estimate is applicable to complex skew
covariances: the Pfaffian Gram bound needs the covariance operator norm,
not positivity of a physical measure. Its binomial expansion controls
all contracted and uncontracted rows of every wedge decomposition.
Thus its input radius remains below two on the entire disc, giving
operator norm at most one there. Cauchy differentiation proves \(16\).

The several-parameter proof uses total path budget
\(\sum_j|t_j|\le1/16\), so \((16k)^k\) is correct for specified ordered
directions. Repeated use of one fixed direction instead gives
\(k!16^k\). The exact scalar-direction extension uses at most eight
edges per path and the stated bound on
\(\|\operatorname{ad}A_e\|\), giving radius \(1/128\) and constants
\(128\), \(k!128^k\). Its coefficients are fixed commuting scalars;
the proof correctly excludes replacing them by the odd Ward coefficients.

### 3. Direct W5 complete coefficient-value estimate

I separately checked equations (8b)--(8c), at the exact W5 value norm
with the coefficient sum outside the gauge supremum. No equivalence with
the C10 exterior-decomposition norm is assumed.

For each original fine coordinate the mean has three possible coarse
color entries at the same spinor position and coarse cell. Each entry
has the individual uniform bound \(e^r/(9\sqrt3)\). Thus its sum of
individual coefficient suprema costs \(h e^r/(3\sqrt3)\), even when
different coefficients attain their suprema at different backgrounds.

For each fixed even contracted subset, the complete covariance Pfaffian
is bounded by its operator norm to half that subset's size. The remaining
coordinates contribute all coefficients of their conditional means.
Expanding by all subsets, taking the coefficient triangle inequality,
and then the individual gauge suprema yields exactly the radius bracket
in (8b). In particular,
\[
h=1:\quad\frac{28}{135}+\frac34=\frac{517}{540}<1,
\qquad
h=2:\quad\frac{56}{135}+\frac34=\frac{629}{540}<2.
\]
This proves the same kernel contraction and Cauchy bounds directly
in the complete coefficient-value norm. Every input coefficient,
source weight, and contracted subset is retained. Infinite or commuting
source families require the stated finite complete weighted sum.

The extension supplies a value-norm bound on the differentiated kernel.
It does not supply the full W5 ordered-jet, direction-weight, support,
or conditional-gauge estimates. The \(66+960g^2\) odd-contact bound
remains C10-only, as explicitly stated in the final proof.

### 4. Graded signs and the odd multiplication cost

Keeping \(\chi\) fixed, the odd variation of
\(\chi-Q\lambda/\sqrt3\) is the even vector
\[
\frac{Q\gamma(F)\xi-g(Q_\xi Q)\lambda}{\sqrt3}
\]
after multiplication by \(g\). For an odd vector paired with the
antisymmetric \(C\), its quadratic form acquires twice the even
variation paired with the original odd vector. The coefficient
\(-3/2\) in the kernel exponent therefore gives exactly equation (10),
including its sign and cubic term.

The same graded calculation for the reference exponent
\(-\lambda^TC\lambda\) gives the positive contact
\(2(\gamma(F)\xi)^TC\lambda\) in equation (15).

The two endpoint rows in each \(g v_{e,a}\) are on distinct sites;
their exact radius-two norm is
\[
g^2\sqrt{\|\xi_x\|_2^2+\|\xi_{x+\mu}\|_2^2}.
\]
Multiplying the complete input by this odd row before applying the
kernel derivative retains its fermionic multiplication cost.
No scalar-direction estimate is substituted for that operation.

For the shift part, the retained and fine rows cost respectively
\(2\sqrt3\) and \(2\). Each complete clover-plane color vector has
norm at most two, and there are six planes. Consequently
\[
(2\sqrt3+2)\,12=24\sqrt3+24<66.
\]
The full forest has 80 edges, maximal degree five, and all three
color directions contribute. Its remaining coefficient is exactly
\[
16\cdot3\sqrt{80\cdot5}=960.
\]
The displayed sum of cell test-spinor norms remains in the estimate;
there is no claim that it is bounded for an extensive test.

## Corrections resolved during this review

1. The full later reference is
   \(\pi_j(U)dU\,d\gamma_0(\lambda)\). Equation (16) now explicitly
   retains \((gQ_\xi\log\pi_j)F\), separately from the derivative of
   the normalized forward gauge kernel. The contact is zero at the
   initial product-Haar reference only. This resolves a possible omission
   if the fermionic-reference formula were used at a later step.
2. The cellwise test-budget statement is now distinguished from a
   functional-support theorem. Clover loops may lie outside the
   averaging cell; their full supports and the input support are retained.
3. The Ward-probe occurrence previously also written \(\chi\) is
   expanded as its original \(\sum_a\gamma(F^a)\lambda^a\), avoiding
   confusion with the retained field.
4. Five imported source copies initially contained one added final
   newline. Removing exactly that additional newline reproduced every
   canonical Git blob. No source mathematics was changed.
5. Equation (13)'s final functional bound uses \(\le66\), including
   zero test spinors and zero inputs. The numerical coefficient inequality
   \(24\sqrt3+24<66\) remains strict. This weakening requires no
   change to the numerical checker or its certificate.

## Replay, provenance, and limits

I independently read the six source inputs listed in
[independent_review_receipt.json](independent_review_receipt.json).
Their final local bytes match the canonical source blobs at main
`aac65b7e7e20d09d761487254c62fb962c06301c` and PR158
`9e1e1902bcf11ccf742f343225146f2ba6a837b8`.

I ran:
\[
\texttt{python -I -B verify\_kernel\_contact.py --check}.
\]
It exited zero. The exact rational constants, both coefficient-value radii, and the
complete 81-site forest passed. [independent_verification.log](independent_verification.log)
records the command output. The receipt pins the final proof, checker,
certificate, Python version, and source digests.

The checker verifies the finite forest and rational inequalities.
It does not verify the all-degree analytic theorem; that theorem was
checked through the C10 norm argument above. No Lean result is claimed.

The underlying full-density norm can still have an extensive physical
input envelope. Its operator bound does not remove that envelope.
At later steps, pulling the step's link directions back to the original
microscopic links requires the actual chain rule and path counts.
The same-law gauge cumulants, complete connected support prices,
reference-gauge variation, and normalized physical source estimates
remain separate required suppliers.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/repo_audit`.

