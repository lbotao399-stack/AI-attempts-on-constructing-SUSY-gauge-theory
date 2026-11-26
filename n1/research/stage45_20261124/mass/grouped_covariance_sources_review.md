# Independent AI review of the complete grouped covariance and sources

24 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, mass/extraction agent. Reviewed author: the separately
tasked source agent. This is an AI mathematical and scope review,
not external human refereeing or formal verification.

Reviewed [grouped_covariance_and_original_sources.md](../sources/grouped_covariance_and_original_sources.md),
equations (1)--(18), against the actual full free family and the
previously reviewed [grouped free mean](../grouped_free_mean.md).

## Complete covariance and pole cancellation

The zero-alias weight obeys \(w_0\ge(2/\pi)^8\), and the norm of
the complete nonzero-alias diagonal is at most \(L\), or \(L/2\)
for the original Wilson member. All four spinors and three colors
occur in those bounds. The reviewer independently substituted
\(G_0=L(G_{bL}-E)/w_0\) into the complete Woodbury identity.
The resulting blocks have the exact orders
\[
 R_{00}=L(E-ED_{bL}E)/w_0,
\]
\[
 R_{0r}=-(I-ED_{bL})q_rG_r/q_0,\qquad
 R_{r0}=-G_rq_r^\dagger(I-D_{bL}E)/q_0.
\]
The rest-rest block remains the full diagonal minus the full Woodbury
term. No inverse is conjugated or commuted in these formulas.

For \(\|E\|\le3/2\), the four numerical block bounds are
\(33L/(4w_0)\), \(11L/(2\sqrt{w_0})\), the same opposite block,
and \(4L\). The determinant of their two-by-two majorant is
\(11L^2/(4w_0)>0\), so its trace bounds its norm. The exact rational
comparison from \(\pi^2<10\) is
\[
 \frac{33}{4}(\pi/2)^8+4<\frac{20881}{64}<327.
\]
For the original Wilson member, the block bounds are
\(4L/w_0\), \(2L/\sqrt{w_0}\), the same opposite block, and
\(5L/4\); the determinant is \(L^2/w_0\). Their trace is less
than \(315L/2<158L\). These bounds extend through physical zero
fibers because the complete lifted matrix is already invertible.

## Complete mean and the original physical source powers

The full mean's zero block is
\(\sqrt L(I-ED_{bL})/q_0\), and its remaining full column has norm
at most \(3\sqrt L\). Its squared bound is less than
\(76201L/64<35^2L\). For the original Wilson member, the corresponding
bound is \(2509L/4<26^2L\). These are Hilbert-space operator bounds;
they do not replace the separately normalized small scalar row bound.

A physical original row with \(\|F_i(a)\|_2\le\sqrt a\,u_i\)
has complete conditional linear cost
\(26h\sqrt{ab}\sum_i\rho_i u_i\). Its complete left-source contact
cost is
\[
 \frac12(158b)a\left(\sum_i\rho_i u_i\right)^2
                =79R\left(\sum_i\rho_i u_i\right)^2,
             \qquad R=ab.
\]
Exponentiating the complete exterior polynomial gives precisely (16).
The physical factor is unchanged: for
\(F_i(a;x)=a^{5/2}f_i(ax)\), its squared row norm is
\(a[a^4\sum_x\|f_i(ax)\|_2^2]\). Every original contact and source
degree, and the scalar conditional Pfaffian, are retained.

## Perturbative geometry and decision

The whole-history coisometry comparison follows from its exact product:
each one-step path costs at most \(8\varepsilon\), their product costs
\(8k\varepsilon\), and the difference of the two full Gram matrices
costs \(16k\varepsilon\). Combined with the complete Dirac first
moment this proves (17), and the resolvent parameter is at most one
half using the \(327L\) bound. Thus (18) is valid under the explicitly
stated common global flat-chart hypothesis.

Accept (1)--(18) at their full free/flat and stated perturbative scope.
The reviewer checked the analytic identities and rational constants;
no separate numerical certificate was needed or claimed here.
The proof preserves all aliases and physical zeros and applies to
allowed flat holonomies and thermal signs by full periodization.

A simultaneous intrinsic curved-history comparison, an interacting
conditional mean and all original composite renormalizations remain
open. This note supplies a genuine cutoff-uniform free linear-source
dictionary, not the signed critical physical hierarchy of C14 or the
interacting trajectory of B08.
