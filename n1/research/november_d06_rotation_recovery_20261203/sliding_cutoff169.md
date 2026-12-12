# R169: sliding cutoff budget and the actual critical-source frontier

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626,
native ChatGPT GPT-6 Astra root. Parent a8c4e8e99abf24a1b98b48fd45ecac426eaf90b0,
frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Read R134
clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 and
collective134.md 97ad7d945335f44be0571344c4142ff9559f9e96, R163
one_link_jets163.md a65631730c0fe801cf40fe9d367464f24b5775e3,
R154 mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c,
R165 retained_fermion_hessian165.md 8cee5ac717ed2d3facd0214323414b976f412643,
R167 coherent_retained_singleton167.md d381822f38841d79237cf58e599a194c8a1a8dd0,
and R168 adaptive_retained_mask168.md 5697987cba48bf787370d24995f177f8966d15c3,
twice_retained_fermion_hessian168.md f9cd5eea33e338ded8152cbad29358c09c5a7723.

## 1. Why the fixed strict interior is not the physical mass trajectory

Main b269cb361075db617fe1ebf15dbb9d66de2fc45b integrates the
Wilson endpoint audit
n1/research/november_majorana_transfer_20261201/wilson_critical_endpoint_supplier_audit_dec12.md.
The audited original thermal Wilson endpoint result is at
5884e998493c44981587568f31c21cfe000da252, under
n1/research/october_ym_majorana_20261124/wilson/signed_window/
critical_mass_subpole_physical_endpoint.md with its distinct review
and critical_mass_subpole_separated_sources.md. Under the original
polynomially normalized physical-word generation, parity-invariant
common supercharge domain/algebra and at least one nonzero
translation generator, the necessary condition is
\(\liminf(-\beta m_N)\ge b_{\rm pole}\).
The strict fixed negative subpole separated **odd** source bound
on the original thermal law is a polynomial factor times
\(e^{-c_b d/\beta}+e^{-c'_{b,K}\beta^2}\). For reflected words with
fixed physical separation this beats each polynomial normalization
both at fixed physical side and on the growing side \(P\asymp\sqrt N\)
used here (then \(d\gtrsim 1/a\asymp\sqrt N\)); the reference hypotheses
on the admissible refinement and complete original words are still
needed. The original nonnegative mass bound covers that alternative
in the endpoint theorem. All odd norms vanish on a strict fixed
subpole subsequence, and density, parity and the algebra would then
annihilate all translations. This is not a theorem about an odd
signed conditional density of our all-AP smooth representative.
It also does not outlaw an even gauge-sector estimate in that window.

Matching the first-order coefficient is not sufficient: the pinned
endpoint theorem gives diagonal ultraviolet magnetic-string roots
approaching that coefficient with normalized but null physical
odd propagation. Therefore proving our even first angular band for
a fixed strictly subpole mass does not complete the physical D06
task. A source transfer on the actual admissible critical trajectory
is an independent missing proof. The following quantitative
analytic tolerance sharpens what that supplier could give us,
without assuming that it exists.

## 2. Positive cutoff and local spectral bounds for \(u=d_\beta/\beta\)

Assume real Wilson mass profiles bounded by \(C/\beta\) in absolute
coordinate value (the profile direction may vary within such an
admitted open real set), original finite stencil and Hermitian
\(H=\gamma_5D\) with uniformly bounded spectrum. This assumption
does not say strict subpole or nonzero determinant. Put
\[
 u=d_\beta/\beta,\quad 0<d_\beta\le1,\quad
 A=W+\beta^{-1},\quad \Lambda_\beta=1+\log(2+\beta/d_\beta).
\]
Keep R129/R134 deterministic rooted heat bounds
\(\|A^{-1/2}E_x\|\le C\),
\(\operatorname{Tr}E_x^*A^{-2}E_x\le C(1+\log\beta)\).
They are bounds for the positive Wilson \(W\), not a lower bound
on the true Hermitian \(H\). The local spectral projector obeys
\(\|A^{1/2}1_{[-s,s]}(H)\|^2\le C(s+\beta^{-1})\), by the same
real-part inequality on its range.

Use the actual R163 smooth angular ramp, width comparable to u, and
the same n boxes with \(n=\lceil\beta\log(2+\beta)\rceil\).
Approximate the cutoff logarithm \(L_u\) by its even Chebyshev
truncation of degree \(R=O(n/u)\). The smooth ramp preserves the
fixed uniform derivative scaling and the Fourier integration bound
\((Cn/(u k))^n\), so fixed C^j errors beat all inverse N powers
when \(d_\beta^{-1}\) is polynomial in \(\beta\), on \(\beta\asymp\log N\).
The constant in degree can be chosen independent of N for every
separately fixed derivative order. Define the actual **positive**
cutoff log determinant \(F_u=\operatorname{Tr}L_{u,R}(H)/4\), not
a conditional Pfaffian. It always defines a normalized compact
probability with finite read \(R\), regardless of physical signed
comparison at this mass.

The R134 twice-shift exact resolvent identity now gives
\(\|A^{1/2}(H+i u)^{-1}A^{1/2}\|\le C(1+d_\beta^{-1})\):
the third term costs \(O(\beta^{-1}/u)\) and the preceding two
are bounded. For \(z=u^2/(|s|+u)^3,\ w=1/(|s|+u)\) the dyadic
projector calculation gives
\[
 \|A^{1/2}z(H)A^{1/2}\|\le C(1+d_\beta^{-1}),\qquad
 \|A^{1/2}w(H)A^{1/2}\|\le C(\Lambda_\beta+d_\beta^{-1}).
\]
Indeed the band of size \(2^j u\) costs \(C(2^ju+\beta^{-1})\)
in \(A\)-sandwich, so for the w bound each band costs at most
\(C(1+2^{-j}/d_\beta)\), and for z use the corresponding
convergent geometric sum. Include the true zero-level interval.
The split \(f=L_u'/2=r+g\), rational resolvent plus clipping
remainder, has the same R134 divided difference estimate
\(|g^{[1]}(s,t)|\le C(z(s)w(t)+w(s)z(t))\) with constants
independent of u. The rational trace derivative is kept as
signed matrix products of the two conjugate resolvents.

The endpoints for a single mass or link direction therefore
give a first trace-derivative bound \(L_d=C(1+d_\beta^{-1})\).
For a simultaneous mass/link direction the R134 exact
trace/Hilbert–Schmidt proof gives
\[
 \|\operatorname{Hess}F_u\|_{\rm op}
 \le H_d
 :=C(1+\log\beta)\big[(1+d_\beta^{-1})^2+
             (1+d_\beta^{-1})(\Lambda_\beta+d_\beta^{-1})\big].
\]
In detail its signed rational term uses two sandwiches, its
positive two-leg remainder uses the z/w sandwich product, and
\(\|A^{-1/2}H' A^{-1/2}\|_{\rm HS}^2
 \le\operatorname{Tr}(A^{-2}(H')^2)\) costs \(C(1+\log\beta)\)
times the squared direction norm by the original bounded
degree stencil. The \(H''\) trace is covered by the single-link
endpoint bound and a sum of squared directions. Fixed polynomial
approximation errors have the same dimension-free direction
estimate. Thus for \(d_\beta=\beta^{-\gamma}\), any fixed
\(0<\gamma<1/2\) gives \(L_d=O(\beta^\gamma)=o(\sqrt\beta)\),
\(H_d=O(\beta^{2\gamma}(1+\log\beta))=o(\beta)\), and
\(R=O(\beta^{2+\gamma}\log\beta)\). A sufficient wider condition is
\(d_\beta\gg\sqrt{\log\beta/\beta}\), for which both displayed
smallness requirements still hold. These are sufficient
analytic tolerances, not sharp barriers.

## 3. Carrying the true fiber estimates with a growing force cap

On a fixed strong first-mask exterior, freeze all but one edited link.
Its true normalized log density divided by \(\beta\) is
\(|B_e|\operatorname{Re}(b_e^{-1}U)+F_u/\beta\).
Here \(|B_e|\in[3/8,6]\). The gradient and Hessian of the
perturbation are \(o(1)\); choose fixed caps at b and -b
and use R167's convex-cap Neumann proof plus the Lyapunov multiplier
\(\exp[-\beta F/2]\) for the actual normalized coefficient F.
The linear vMF profile has uniformly negative Hessian in the max
cap, positive Laplacian in the anti-cap, and nonzero slope in the
annulus. The derivatives' smallness preserves the proof and gives
a genuine single-site \(c\beta\) gap **without** comparing
bounded density ratios \(e^{O(L_d)}\).
Moreover for \(\theta=d(U,b_e)\),
\(|F_u(U)-F_u(b_e)|\le L_d\theta\). On a cap of radius
\(\beta^{-1/2}\), this tilt costs a constant since \(L_d/\sqrt\beta\to0\),
giving a lower normalization of order \(\beta^{-3/2}\) relative to
the gauge mode. The upper density is bounded by
\(e^{-c\beta\theta^2+L_d\theta}\) relative to that same reference.
Completing the square or rescaling the radial integral shows
\(\mathbb E\theta^2\le C/\beta\), uniformly under true conditionals
and hence their full marginal. The original R154 integrated
Bochner with off-diagonal Hessian \(O(H_d)=o(\beta)\)
then supplies the true first-mask joint gap. Its weighted
conditional covariance uses range \(R\) and a weight parameter
\(c\log(\beta/H_d)/R\), still a polylogarithmic fine length;
no fixed \(\beta^{-2}\) exponent is silently kept.

The R165 exact first relative log quotient now has Hessian
\(O(H_d)\) and per-link force \(O(L_d+1)\). The accounting is
the same as there: aligned first velocities have bounded local
incidence, first trace derivatives carry \(L_d\) in the acceleration
term (which is no larger than \(H_d\)), and \(g'\) radial variance
and \(g''\) normalized-law difference are \(O(\|a\|^2)\) by the
true thermal moment. The aligned trace-score variance is
\(O(H_d^2/\beta)\) from the actual joint gap, so it is \(o(H_d)\).
A single held variation involves only finitely many aligned links
and star length derivatives \(O(\beta)\) multiplied by
\(O(\beta^{-1})\) radial differences, giving the stated retained
first per-link force. The actual first mass mark is its exact
normalized conditional mean, with size now \(O(L_d)\).

On a fixed certified open star-disjoint second branch of R168,
the pure integrated gauge cone functions are unchanged, and the
true relative first Hessian \(H_d=o\beta\) and force \(L_d=o\sqrt\beta\)
allow exactly the same one-well and true thermal concentration
argument about each pure mode. The second mask joint integrated
Bochner uses \(H_d=o\beta\) again. In R168's second aligned
log quotient, every radial derivative has the same zero linear
jet at the pure mode, the full explicit Hessian is \(O(H_d)\),
and normalized covariance terms cost at most
\(C(1+H_d/\sqrt\beta)^2=O(1)+o(H_d)\).
Hence the exact twice-retained relative Hessian is still \(O(H_d)\)
and its mass derivative is the twice-conditioned
\(O(L_d)\) true **cutoff-law** source. The same conditional proof
does not differentiate hard adaptive selection. Any use of spatial
exception rates along a moving mass requires separate actual
probability control from the original normalization.

## 4. The required critical supplier remains an actual signed statement

The companion [hard-gap invoice](signed_gap_invoice169.md) shows that a whole original good-event gap on this polylogarithmic scale, together with an absolute superpolynomial clipped-tail bound on the same thermal law, would actually annihilate propagating odd sources. Therefore the analytical tolerance below is for the positive cutoff mechanics; a compatible physical supplier cannot simply reuse this hard-gap transfer wholesale. It must keep the soft physical sector or use a different source-sensitive comparison.

Nothing above proves a physical gap \(u\) at the tuned mass, or
constructs a common interacting trajectory. For transfer of even
bounded gauge tests one needs \(Z_m>0\), a genuine good event with
correct Pfaffian sign and every relevant singular value \(\ge u\),
and a uniform normalized exceptional **clipped comass** bound
beating the intended powers. On the good event the cutoff
agrees with the physical log absolute determinant (with
superpolynomial approximation error); on the exceptional event
\(L_u(s)\le\log\max(s^2,u^2)\) invokes that comass, not a plain
probability. These conditions would compare the normalized laws
by splitting the two integrals. Comparing actual physical source
insertions also needs the appropriate uniform source/cofactor
and real-profile estimates of R87/R134 or their replacements,
not just gauge TV. No marked heat or sharp projector comparison
is inferred.

This isolates a quantitative tolerance for the cutoff part of any
near-pole supplier: analytic first and certified second fiber
mechanics need not stop at fixed \(u\asymp\beta^{-1}\); they survive
the stated sliding scale **in the positive representative**.
Whether the true normalized physical Wilson system can furnish
that supplier remains open. The actual held angular covariance,
the full critical source hierarchy and D06 acceptance are not
proved by this extension.

