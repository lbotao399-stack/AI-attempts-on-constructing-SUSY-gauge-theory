# B08: complete reference Gram control and local physical response

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Task: Issue149 / cliff40-15, under the original B08 task in Issue104.  
Scientific parent: e73b5f462ca661f3fee0d7b365915e79d7c921d9, PR166.  
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.  
Frozen criterion: b1ad828db63243a62941cc7416fe970710ffc654.  
**B08 remains open; accepted Wilson score remains 40.**

This packet directly addresses the previous limitation that a small signed
reference defect did not bound the positive Gram expression. It now bounds
that complete reference expression and its first two mass responses. It
also proves an arbitrary-link local cubic identity, absolutely summed local
mass responses for the complete identity-Gaussian cubic source, and an exact
first-response inequality for the actual fully integrated physical currents.

These results use finite-regulator source algebra, complete Gaussian kernel
bounds and full thermal trace identities. No interacting spectral gap,
exponential physical clustering, or infinite-volume spectral theorem is a
hypothesis. All original source spinors, colors, spatial modes, thermal
images and required coarse integrations retain their respective roles.

## 1. The positive reference Gram comparison is now bounded

The subscript zero below denotes the previously identified complete compact
reference: each two-current amplitude is divided by g squared, and then
g tends to zero at each fixed N. With the inherited original currents,
the new theorem is

\[
\boxed{
0\le
\frac{(c_{2,0}^2-c_{1,0}^2)
 [c_{2,0}\ell_2(\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0})-s_{2,0}^2]}
 {(c_{1,0}\partial_0^cc_{1,0}-c_{2,0}\partial_0^cc_{2,0})^2}
\le\frac{2\cdot10^{71}(1+M)^4e^{2M}}{N^4}.}
\]

Its domain is 3 dividing N, t=N/3, N at least
10 to the power seventeen times (1+M) squared times exp(M/2), and
|m| at most M/N, for M nonnegative. This also lies in the original signed
cap. At the stronger explicit threshold

\[
N\ge10^{18}(1+M)^2e^{M/2},
\]

the ratio is at most 1/[5(1+M)^4], hence strictly below one quarter.
The first and second mass derivatives, divided respectively by N and
N squared, obey the full quotient bounds (7) and (8) in the proof.
At zero mass, N to the fourth power times this ratio has a strictly
positive, absolutely convergent exact limit.

The proof computes the entire supercurrent selfcorrelation and both
centered source differences. The exact scalar factor

\[
\frac{(1+m)-(1+m)^{-1}}2
\]

cancels the retained harmonic contribution to the shifted selfcorrelation.
The remaining complete rational numerators have minimum weighted degree
eight. Their all-momentum coefficient sums give the N to the power minus
ten selfcorrelation bound, from which the displayed positive Gram estimate
follows. The calculation includes all 36 clover-plane pairs and both
thermal images. It is not an inference from the previous signed defect.

Proof: [complete_reference_gram.md](reference/complete_reference_gram.md).  
Distinct internal AI review:
[independent_review_saturation.md](reference/independent_review_saturation.md).

## 2. The original cubic has an exact arbitrary-link difference form

With the original adjoint transports and Lie generators, the complete
point-split cubic source is exactly

\[
\begin{aligned}
B_{\rm cubic}(U;x)=\frac1\beta\sum_{\mu,a}
\gamma_\mu\lambda_x^a\lambda_x^TC\operatorname{ad}(T_a)
\Big[&(1+\gamma_\mu)
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1}\lambda_{x-\mu}-\lambda_x)\\
&-(1-\gamma_\mu)
 (\operatorname{Ad}U_{x,\mu}\lambda_{x+\mu}-\lambda_x)\Big].
\end{aligned}
\]

This holds at every original compact link configuration. Both incoming
and outgoing terms, every temporal seam sign, and the full second
difference remain. The four-direction coincident cubic cancellation is
credited to the newly merged E07 inventory; the new content here is its
exact finite-lattice all-link identity and complete coefficient accounting.
All 108 ambient source coordinates remain. The complete unexpanded
difference rows have 273 monomials and coefficient price 336/beta per
output spinor. A gauge derivative must also differentiate each transport;
the identity alone does not give a uniform interacting difference norm.

Proof: [covariant_cubic_difference.md](cubic/covariant_cubic_difference.md).  
Distinct internal AI review: [cubic review](cubic/independent_review_reference.md).

## 3. Complete Gaussian cubic responses are summable through two local marks

At identity links, every cubic monomial has three distinct colors. The
full normalized Gaussian contraction has three crossing lines. The two
endpoint differences may act on the same crossing line or on different
ones; both cases are included. For 3 dividing N, N at least twelve,
t=N/3, |m| at most 1/2592, and N|m| at most M, the complete source-matrix
coefficient norm satisfies, for j=0,1,2,

\[
\begin{aligned}
N^{8-j}\sum_{\boldsymbol x}
\left\|\partial_m^j
\left\langle B_{\rm cubic}(1;t,\boldsymbol x)
B_{\rm cubic}(1;0)^T\right\rangle_{\rm Gaussian,m}\right\|_{\rm coefficients}
\le{}&\frac{41917575375528270794695093411381248}{\beta^2}
j!4^j(1+M)^2\\
&\times e^{-N|\log(1+m)|/4}.
\end{aligned}
\]

All spatial momenta and all first-two zero-mode mass coefficients remain.
On the entire signed cap, for N at least six and divisible by three,
the full four-dimensional sum and its absolutely summed first and second
local normalized mass responses have the respective bounds

\[
\frac{1344^2}{\beta^2}
\left\{97\,2^{27}3^{27},\quad
101\,2^{47}3^{33},\quad
323\,2^{67}3^{38}\right\}.
\]

The mass density is the original full lambda-transpose C lambda over two
at each insertion site. All insertion coincidences and contacts remain;
vacuum-only terms cancel before the absolute local sums. The local profile
disk sup |delta m(z)| at most 1/(2N) justifies the finite marked Gaussian
identity. The displayed susceptibility bounds themselves are independent
of lattice volume. Their summability uses polynomial decay, including at
zero mass. The antiperiodic free inverse bound used to justify the disk is
a finite kinetic fact, not a positive physical mass-gap hypothesis.

Proof: [local_cubic_difference_response.md](connected/local_cubic_difference_response.md).  
Distinct internal AI review:
[independent_review_root.md](connected/independent_review_root.md).

## 4. The full interacting response has an exact connected Gram inequality

The complete physical four-step source kernels and all thermal factors are
differentiable on finite compact parameter rectangles inside beta positive
and m greater than minus one, at 5 at most t at most N minus 5. Their
canonical source normalization cancels exactly before differentiation.
Integer transfer products and the actual all-character kinetic square root
give the required derivatives without an inverse physical transfer.

On the original signed mass cap |m| at most 1/2592 and the chart c_2>0,
the full real Hilbert–Schmidt source columns give equation (20) of the
proof: an upper bound on the actual first derivative of

\[
\frac{c_1\tau_2-c_2\tau_1}{c_2^2},\qquad
\frac{c_1b_2-c_2b_1}{c_2^2}
\]

by complete positive first-mark Gram expressions. Every source-kernel,
action, propagation and normalization derivative is retained. The common
scalar response and the explicit bare-mass term cancel in the full
two-copy expression before Cauchy–Schwarz. The implicit interacting mass
and coupling responses remain. The common partition cancels; this result
introduces no quantitative partition lower-bound prerequisite.
The positive chart c_2>0 holds automatically wherever the original
current determinant is nonzero; no normalized claim is made at c_2=0.

For original RC the derivative is at fixed bare beta. For RC-prime it is
the already defined directional derivative

\[
\partial_m-
\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta
\]

where its denominator is nonzero. No coupling-domain conclusion is inferred
from writing that direction.

Proof: [physical_connected_first_response.md](response/physical_connected_first_response.md).  
Distinct internal AI review:
[independent_review_root.md](response/independent_review_root.md).

## 5. The exact remaining B08 estimate

The reference Gram ratio and its ordinary mass derivatives are now bounded.
The actual physical first-mark Gram is a different complete interacting
quantity. Neither those reference ratio derivatives nor the Gaussian local
cubic cumulants have yet been shown to bound it after both complete coarse
integrations. A uniform interacting comparison at the original current
signal scale, its physical response, actual critical-mass matching, endpoint
signs, and trajectory-domain control remain required. The original prescribed
bare trajectory g_N squared equals K_0/log N and the original criterion
are unchanged. No new spectral or partition prerequisite is substituted.

## Verification and attribution

| Component | Author | Distinct internal AI reviewer | Certificate checks |
|---|---|---|---:|
| Arbitrary-link cubic identity | /root | /root/b08_reference_response | 17,259 |
| Complete cubic local responses | /root/b08_connected_saturation | /root | 6,401 |
| Complete compact-reference Gram | /root/b08_reference_response | /root/b08_connected_saturation | 50,547 |
| Actual physical first response | /root/b08_determinant_signal | /root | 1,519 |

All authors and reviewers are ChatGPT, GPT-6 Astra Pro, operated by
Li Botao. The four certificates contain **75,726 checks**. Each has a
separate read-only replay; the response replay also counts its certificate
comparison, reporting 1,520. Finite fixtures are exact algebra checks;
they do not prove uniform interacting bounds. Analytic proofs, verifier
scope, contributor interactions and hash receipts are recorded separately.
The final integration review is in [INTEGRATION_REVIEW.md](INTEGRATION_REVIEW.md).
The frozen component working-date labels are clarified in
[PROVENANCE_NOTES.md](PROVENANCE_NOTES.md).

Run all four frozen replays with Python 3 and SymPy available:

    python3 -I -B reproduce.py --check

This packet adds research evidence. It does not award milestone credit.
