# Half-tilt exact block update for a native absolute source envelope

Fix the original AP Wilson–Majorana configuration except for one link \(q\in S^3\), including the link's true neighboring Wilson staple \(h\). At fixed other links the raw oriented vacuum and any complete separated two-clover component are real polynomials \(p_j(q)\) of degrees at most 8 and 10, respectively. The rank argument is the one in WARD_NATIVE_ABSOLUTE_EXTERIOR_COVERAGE; work in the polynomial representation at Pfaffian zeros, never divide by a local sea. Fix a finite, predeclared list of row combinations and positive multipliers \(\lambda_j\), and let \(A(U)=\sum_j\lambda_j|F_j(U)|\) on the actual unrestricted field. Include the original oriented vacuum as one row if a vacuum ratio is needed. The exact positive reference has density \(e^{-\beta S(U)}A(U)/Z_A\), assuming nonzero finite \(Z_A\). This is an importance measure, not a reinterpretation of the signed theory.

## Computable envelope without an expensive maximum search

Write \(H=|h|\). Rotate only the integration coordinates on the link quaternion so the staple axis is the first coordinate (choose any axis at \(H=0\)). No link gauge transformation or change of boundary signs is needed. With \(u\in\mathbb R^3\), use
\[
 q(u)=\frac{(1-|u|^2,\,2u)}{1+|u|^2},\qquad
 Q_j(u)=(1+|u|^2)^{d_j}p_j(q(u)),\qquad
 Q_j(v/\sqrt{1+H})=\sum_{\alpha} c_{j,\alpha}v^\alpha .
\]
The rotated \(Q_j\) is polynomial through total degree \(2d_j\). For arbitrary Link inputs one can obtain its coefficients either by exact native bordered arithmetic or from degree-validated interpolation, with outward intervals. In the latter case all represented polynomial coefficients must be enclosed, not just fitted values. Let \(x=|u|^2/(1+|u|^2)=(1-q_0)/2\), \(k=|\alpha|\). Each stereographic monomial satisfies
\[
 \frac{|v^\alpha|}{(1+|u|^2)^{d_j}}
 \le[(1+H)x]^{k/2},
\]
since \(k\le2d_j\). Choose \(b_k=\lceil\sqrt{\max(2^k,k!)}\rceil\), including \(b_0=1\). For \(H\ge1\), put \(y=(1+H)x\): the squared monomial bound after attenuation is \(e^{-2Hx}y^k\le e^{-y}y^k\le k!\), using the \(k\)-th positive term in \(e^y\). For \(0\le H\le1\), instead \(y\le2\). Thus
\[
 \sup_q e^{-H(1-q_0)/2}A(q)\ \le\
 B:=\sum_{j,\alpha}\lambda_j\,|c_{j,\alpha}|\,b_{|\alpha|}.
\tag{1}
\]
Use coefficient absolute upper endpoints for a directed implementation; retain the continuation at the stereographic pole. \(B\) is data-dependent but explicit from the same native row tape. In contrast to the trivial global bound \(\sup A\) with a uniform proposal, it does not carry an explicit \(e^H\) loss or sample a narrow near-flat chart. The polynomial coefficients may still give a large actual bound. A fiber with \(B=0\) has no probability under the target marginal; define its update arbitrarily. If exact coefficients are not zero but a chosen directed acceptance test is inconclusive, refine arithmetic rather than assuming rejection.

## Exact proposal, acceptance, and a measurable throughput certificate

Let \(Z(a)=\int_{S^3}e^{-a(1-q_0)}d\sigma\). Draw the **positive vMF** proposal \(e^{-H(1-q_0)/2}d\sigma/Z(H/2)\) and accept it with probability \(e^{-H(1-q_0)/2}A(q)/B\). The product of proposal and acceptance is exactly proportional to the native absolute-source conditional with the original full staple. To sample it without a directional grid, the scalar \(z=1-q_0\) has density proportional to \(e^{-az}z^{1/2}(2-z)^{1/2}\) on \([0,2]\), \(a=H/2\). For \(a>0\), an exact Gamma(3/2, rate \(a\)) draw on \([0,\infty)\), accepted with probability \({\bf1}_{z\le2}\sqrt{1-z/2}\), gives the desired scalar. Use Haar and the exponential accept test instead for \(a\le1\), including \(H=0\). Given \(q_0\), the three-vector direction is independent uniform on \(S^2\). Uniform threshold decisions can be implemented by progressively tightening directed arithmetic; a continuous threshold gives ties probability zero.

For a state-specific lower bound on the full conditional rejection acceptance, evaluate **only signed-polynomial moments** \(M_{j,2},M_{j,4}\) under the genuine full staple vMF law at \(H\). Interpolation of \(L^1,L^2,L^4\), or Hölder applied to \(|p|^{2/3}|p|^{4/3}\), gives \(\mathbb E_H|p_j|\ge M_{j,2}^{3/2}/\sqrt{M_{j,4}}\) for a nonzero row, interpreting zero rows as zero. Hence
\[
 \eta\ge\eta_*:=\frac{Z(H)}{Z(H/2) B}
        \sum_j\lambda_j \frac{M_{j,2}^{3/2}}{\sqrt{M_{j,4}}}.
\tag{2}
\]
All moments are of powers of the unchanged signed polynomial, not approximate signs. Haar monomial moments on \(S^3\) are zero for any odd exponent; for even exponents \(2a_i\) they are \(\prod_i(2a_i-1)!!/[2^{\sum a_i}(1+\sum a_i)!]\). Expand the exponential after rotation around the staple axis with a genuine Taylor tail bound and compute directed integrals of \(p_j^2,p_j^4\). For example expand \(e^{Hq_0}\) before multiplying by \(e^{-H}\); the absolute uniform tail after order \(L\) is bounded by \([H^{L+1}/(L+1)!]/(1-H/(L+2))\) for \(L+2>H\). In multiplication by the nonnegative powers one can use any certified absolute polynomial norm. A semi-empirical mean acceptance or approximate floating M2/M4 is not a certificate. Numerically the cost is dominated by native coefficients and tape evaluation; no throughput or conductance claim follows from this construction alone.

## A universal (conservative) floor with no staple-length loss

For a normalized polynomial on the cube \(C=[-1/2,1/2]^3\), use the coefficient norm \(\|Q\|_b=\sum_\alpha |c_\alpha|b_{|\alpha|}\) and
\[
 K_d=\sum_{|{\boldsymbol n}|\le 2d}
       \prod_{i=1}^3(2n_i+1)\left\|\prod_{i=1}^3P_{n_i}(2v_i)\right\|_b.
\]
Legendre orthogonality on the unit-volume cube, together with \(|P_{n_i}|\le1\), gives \(\|Q\|_b\le K_d\int_C |Q|\,dv\). Apply this to \(Q_j(v/\sqrt{1+H})\). In the same cube \(|u|^2\le3/[4(1+H)]\), \(e^{-2Hx}\ge e^{-3/2}>1/5\), \((1+|u|^2)^{d_j+3}\le(7/4)^{d_j+3}\), and normalized stereographic Haar is \(4\pi^{-2}(1+|u|^2)^{-3}du\). Thus the unnormalized full-staple integral of row \(j\) is at least
\((2/25)(4/7)^{d_j+3}(1+H)^{-3/2}\|Q_j(v/\sqrt{1+H})\|_b/K_{d_j}\).
The proposal normalizer \(Z(H/2)\le 8(1+H)^{-3/2}\): for \(H\ge1\), bound its scalar integral by the full Gamma integral with \(\sqrt{2-z}\le\sqrt 2\); for \(H<1\) use \(Z\le1\). For exact coefficient envelope \(B\) in (1), the rejection acceptance is therefore uniformly at least
\[
 \frac1{100}\min_j \frac{(4/7)^{d_j+3}}{K_{d_j}} .
\tag{3}
\]
For a directed envelope with additional padding, multiply this floor by the exact-to-padded envelope ratio, or use (2) with the padded envelope directly. Formula (3) establishes there is no unavoidable staple-length exponential loss in this local design, but the finite degree constant is conservative and should not be used as a practical runtime estimate. Formula (2) can measure the actual certified cost.

## Native two-history readout and finite compute error

For a raw source included in \(A\), set \(X_j=F_j/A\) where \(A>0\), and zero elsewhere. Then \(|X_j|\le1/\lambda_j\) even across a sea zero (the reference may have positive mass near these zeros). Two **independent** captures from the same positive reference supply the original ordered raw numerator via \(\mathbb E[X^TC X']\): this is the original product of raw single-history integrals divided by \(Z_A^2>0\). No same-history product is substituted. For a signed-vacuum-normalized determinant the further denominator is \((\mathbb E X_{\rm vac})^2\), requiring a genuine nonzero signed vacuum control. The reference multipliers can be chosen from a separate pilot and frozen before estimating the sign; they cannot be chosen anew by state without changing the reference \(A(U)\).

Cap the number of rejection attempts for one update at \(T\) and couple it with the exact update: the only discrepancy is when all \(T\) tests reject (or a certified accuracy/decision cap fails). The one-step TV bound is \((1-\eta_*)^T\), plus a union budget for any finite-resolution accept/reject ambiguity. Telescoping gives an additive bound across successive approximate updates versus the *same-start* exact Gibbs chain; a uniform \(\eta_*\) over the states used, or an expectation of the bounds along the coupled exact trajectory, is needed for an unconditional bound. This is not a burn-in bound. If one-history outputs are each within TV \(\delta\) of the desired stationary importance law (including initialization/mixing error), independent sampling gives joint TV at most \(2\delta\). Consequently the deterministic two-history bias for the entire original bilinear is bounded by
\[
 4\delta \sum_{ij} |C_{ij}|/(\lambda_i\lambda_j).
\]
No unbounded ratio and no fictitious positive law for the original signed Pfaffian occur. This identifies an implementable native conditional and a measurable local certificate. Full-volume mixing/normalization and the ambient sign remain open. The same method covers a fixed differentiated contact only after its actual one-link polynomial degree has separately been justified.

## Replay

The companion passes 46,581 exact rational checks: stereographic monomial bounds at native degree cutoffs, the normalized Haar moment recurrence, exact half-tilt product and signed readout on finite rational fixture weights, the \(L^1\) moment inequality, and degree-20 shifted Legendre orthogonality/constants. For \(d=10\), the fallback in (3) is between \(8\cdot10^{-31}\) and \(9\cdot10^{-31}\), so (2), tighter envelopes and actual pilot timings matter. The finite weight fixtures are algebraic, not a physical \(N=36\) gauge Monte Carlo measurement.
