# Exact stratified radial lift of the original native absolute reference

Freeze the exterior of one native Wilson link, rotate the integration coordinates to its true fundamental staple axis, and let \(\mu(dr)\) be the positive Wilson-only normalized scalar law on \([-1,1]\), \(d\mu\propto e^{H(r-1)}\sqrt{1-r^2}\,dr\), with uniform transverse sphere. All seven current/vacuum rows \(p_j(r,n)\) are the original raw oriented cofactor polynomials; no division by the target Pfaffian is used. Let \(A(r,n)=\sum_j\lambda_j |p_j(r,n)|\) with fixed positive weights, \(a(r)=\mathbb E_n A(r,n)\), \(a=\int a(r)\,d\mu\), and \(N_j(r)=\mathbb E_n p_j(r,n)\), \(\nu_j=\int N_j(r)\,d\mu\). The exact positive original reference has conditional link density \(A/a\) against this positive Wilson-only law. Its exterior marginal will **not** be changed.

The native angular degree bound and a positive cubature as in WARD_NATIVE_ROTATING_DESIGN_ABSOLUTE_PROJECTION give, at each radius,
\[
 D(r,R)=\sum_i w_i A(r,Rn_i),\qquad \mathbb E_R D(r,R)=a(r),
 \qquad D(r,R)\ge V(r):=\sum_j\lambda_j|N_j(r)|.
\]
This keeps the original absolute rows in the denominator, not the absolute values of the projected signed rows. Each \(N_j(r)\) is a genuine polynomial in \(r\) (even when row center parity applies): angular projection leaves only even powers of the transverse coordinates, which give factors of \(1-r^2\). Hence \(\nu_j\) is deterministic once the finite signed radial polynomial has been recovered and integrated against the original positive Wilson moments. Such recovery can use ordinary outward interpolation plus positive degree-exact angular cubature, with no inference about the absolute radial denominator integral.

## A lift with equal tilted radial masses, not equal coordinate lengths

Choose \(M\) using only the frozen exterior, and partition the true \(\mu\) by its quantiles into intervals \(I_i\) of mass \(1/M\). On a conceptual product base law draw independently \((r_i,R_i)\) with \(r_i\sim\mu(\,\cdot\,|I_i)\) and Haar \(R_i\), and let \(D_M=M^{-1}\sum D(r_i,R_i)\). The exact acquisition algorithm needs one draw from the **existing** original absolute reference:

1. Keep its exterior and learn the stratum \(i\) of its radius.
2. Use the existing angular lift in that slot: draw a node index with weights \(w_j\), and condition a Haar rotation to send that node to the sampled native transverse direction (draw uniformly on the rotation coset).
3. Draw all other radii and rotations independently from their base stratum laws.

Indeed, original selection chooses slot \(i\) with probability \(\int_{I_i}a(r)d\mu/a\); angular lifting gives density proportional to \(D(r_i,R_i)\) against base at that slot. Summing out the size-biased slot yields density exactly \(D_M/a\) against the product base. Empty or zero-reference strata need no size-biased draw; their base law is still sampled correctly. Generating an unweighted radial radius in place of the actual supplied radius would destroy this identity. Positive conditional Wilson quantiles can be specified exactly by monotone CDF inversion via the original scalar density. A directed implementation uses certified integral comparisons and continuous uniform inputs, for which ties have probability zero.

Under the lifted law the **deterministic-numerator** reader \(\nu/D_M\) has conditional expectation \(\nu/a\), hence leaves every original globally integrated raw row unchanged. This replaces the signed numerator by its exact Wilson moment, not by a fitted estimate. It is not in general the conditional expectation of the sampled \(p/A\) on the radial bundle (that would use a random signed numerator). An analytic covariance bound, not unconditional variance monotonicity against arbitrary previous estimators, justifies its use. For two genuinely independent reference histories lifted independently, the native ordered bilinear equals the same product of integrated raw means; no within-bundle diagonal substitutes for independence.

## A vacuum-independent floor and actual covariance

Put \(v=\int V\,d\mu\), \(B=\operatorname{TV}_{[-1,1]}(V)\). On every base bundle,
\[
 D_M\ge\frac1M\sum_i\inf_{I_i} V\ge v-B/M.
\]
The second bound holds by summing interval oscillations. The total variation is explicitly bounded using signed radial polynomial coefficients or directed derivative integrals; \(\operatorname{TV}|P|\le\operatorname{TV}P\). If \(\nu\ne 0\) then \(v>0\), even if there is no positive vacuum lower bound. Choosing \(M\ge 2B/v\) gives \(D_M\ge v/2\). If \(\nu=0\), take the zero deterministic reader and no floor is needed. Tight interval-specific infima can replace the conservative global total variation. This is a quantitative cost sufficient for a finite covariance, not a claimed efficient cost on every native environment.

The conditional excess covariance over the fully conditioned reader \(\nu/a\) is exactly
\[
 (\nu/a)(\nu/a)^T\,\mathbb E_{\rm base}\!\left[\frac{(D_M-a)^2}{aD_M}\right].
\]
With \(L=v-B/M>0\), it is bounded by \((\nu/a)(\nu/a)^T \operatorname{Var}_{\rm base}(D_M)/(aL)\). For independent within-stratum draws, writing \(\sigma^2(r)=\operatorname{Var}_R D(r,R)\) under Haar, one obtains
\[
 \operatorname{Var}_{\rm base}(D_M)
 =\frac1M\int \sigma^2(r)d\mu+\frac1{M^2}\sum_i\operatorname{Var}_{\mu|I_i}(a(r))
 \le \frac1M\int \sigma^2(r)d\mu+\frac{\operatorname{TV}(a(r))^2}{4M^2}.
\]
The final inequality is Popoviciu on each cell and summing squared oscillations. Averaging \(K\) independently Haar-rotated angular designs in each cell replaces the first term by \(1/(MK)\); the exact acquisition still uses only one original draw, with one uniformly selected angular slot size-biased within its supplied radial stratum. The floor is unchanged. Absolute radial variation is finite despite endpoint coordinates: in \(\theta=\arccos r\), \(p_j(\cos\theta,\sin\theta\,n)\) is a trigonometric polynomial of degree at most \(d\), so the absolute-row variations are bounded by its derivative integral, or by \(\pi d\) times a certified sup bound via Bernstein on the full periodic \(\theta\)-circle. A monotone reparametrization preserves total variation. This establishes an \(M^{-2}\) radial component but leaves the outer conditional mean covariance \(\operatorname{Cov}_{\rm exterior}(\nu/a)\) untouched. The method requires genuine calibrated radial data; two fixed test slices alone cannot establish an exterior variance, endpoint sign, or scoring result.
