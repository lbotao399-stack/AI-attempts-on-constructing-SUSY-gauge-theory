# Extensive native scalar histories: uniform signed restoration and pressure monotonicity

Donor head: a6dc90a32879d4877fd7a3ea2c1ee192cbeb67e4; see [uniform angular restoration](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md) and [local complex-source jets](SIGNED_LOCAL_COMPLEX_MASS_RESPONSE.md). Work in that donor's strict strip, cutoff calendar, and retained-zero setup. This extension is not a claim at the tuning target. Let \(q_x=m+u_x\) be an arbitrary deterministic real onsite profile satisfying \(-b_0/\beta\le q_x\le M\), independently at every fine site; \(b_0\) is the donor's strict constant. In particular \(\|u\|_1\) need not be small, and the profile can be extensive. The native history (all gauge weights, tags, normalized noise, terminal contact and collapsed lift) is unchanged. Keep the angular flag determined by the original gauge links, not by the scalar profile.

## Uniform positive reference in the tilted units

For an angular history write \(D_q=D_0+\sum_xq_xP_x\), with \(D_0\) including the same AP operator and nonnegative terminal lift as the donor. Put \(A_q=D_q+\delta P_E\), \(E\) the angular bad set (or its forced-box version when testing a flag). Pointwise \(q\ge-b_0/\beta\) gives the identical lower form \(H_U=\theta W_U+hI\) on each positive auxiliary; the heat-diagonal constants and the \(Q\)-row costs are thus unchanged. This lower form holds in all terminal frozen hybrids and along every bonus interpolation in the donor. In particular, the full oriented positive Pfaffian is used throughout.

In the donor's forced-box proof compare the actual and frozen terminal blocks at **the same** \(q\). The rank estimates pay \(C(1+B/L)^4\log(2+L)\) as before. Internal fine-link variations change only the Wilson hop and the Wilson staple once terminal factors are frozen; onsite \(q\) is a diagonal spectator with zero link derivative. The one-link bound on the log-Pf oscillation uses the same heat-diagonal bound, not a comparison between weights at \(q=0\) and at \(q\). For the feasible depths and strict margins of the donor, the same conditional upper probability \(e^{-cv}\) holds for the target flag uniformly in \(q\). Returning to the unforced law uses trace cost \(C\delta v\); exterior measurability and product flag tails are preserved. The donor's final-gauge conditional variant under its extra depth/stiffness condition likewise follows. No profile is allowed to depend on the internal gauge variables being integrated.

Let \(Z_+(q)\) be the full positive auxiliary normalizer using \(A_q\), and \(Z(q)\) the original signed normalizer using \(D_q\). The joint gauge/history weight, including positive terminal contact, is the same in both. In the native signed expansion \(p(D_q)=p(A_q-\delta P_E)\), use undivided oriented Pfaffian minors. Heat/Gram domination costs \(C\) per local charge pair, and at most \(Ch^{-1}\) per general unit pair. Thus the absolute integrated removal defect in units **\(Z_+(q)\)** is bounded by the original product-flag tail applied to \((1+C\delta)^{6|E|}-1\). For each fixed finite number of marked pairs the same argument applies, retaining their source labels and using the absent angular removal to identify the positive auxiliary term. Concretely \(Z(q)/Z_+(q)=1+O(e^{-c'\beta^2})>0\). Any fixed locally supported source minor with bounded rows has the same normalized signed-vs-auxiliary error, and fixed arbitrary unit rows absorb their polynomial \(h^{-1}\) factors into the exponential. This proof never divides by a configuration's signed Pfaffian and does not pay \(e^{C\sum |u_x|}\).

For extra complex sources \(z\) with \(\sum|z_x|\le r\), the same argument expands \(\sum z_xP_x\) in addition to the angular removal. The local Gram bound gives \(\prod_x(1+C|z_x|)^6\) uniformly around every such real \(q\). Choosing a fixed sufficiently small \(r>0\) gives \(|Z(q+z)/Z(q)-1|\le1/2\) and the corresponding uniform Cauchy estimates. These are local complex discs about an extensive family of real centers, not a complex polydisc with arbitrary extensive phases.

## Original signed pressure derivative and same-history telescoping

The derivative at one fine site has a uniform strictly positive lower bound for bounded \(M\). For a site unit component \(e\), put \(v=A_q^{-1}e\). The AP Wilson finite hop and the bounded onsite terms have bounded column \(\ell^1\) norm; the collapsed lift's absolute row and column sums are \(O(1/L)\) in the native assembly (as in the donor's weighted decay argument). Thus \(\|A_q^*e\|_1\le C_M\). The heat domination gives \(\sup_{x,y}\|(H_U^{-1})_{xy}\|\le C\), by the site-diagonal estimate and positive Cauchy–Schwarz. Consequently
\[
1=|\langle A_q^*e,v\rangle|^2
 \le (C C_M^2)\langle v,H_U v\rangle
 \le (C C_M^2)\operatorname{Re}\langle e,A_q^{-1}e\rangle .
\]
Also \(\|P_xA_q^{-1}P_x\|\le C\) by \(A_q=H_U^{1/2}TH_U^{1/2}\), \(\operatorname{Re}T\ge I\). The oriented derivative on the positive auxiliary is \(\partial_{q_x}\log p(A_q)=\frac12\operatorname{ReTr}(P_x A_q^{-1})\) and hence uniformly bounded above and below on every history. Integrating this and applying the signed one-pair restoration gives, for sufficiently large \(N\),
\[
 0<c_M\le\partial_{q_x}\log Z(q)\le C_M',\qquad
 |\partial_{q_x}\log Z(q)-\partial_{q_x}\log Z_+(q)|\le C_M'e^{-c'\beta^2}.
\]
The coefficients on the left are responses to a physical fine-site scalar mass insertion with original normalization, not to a frozen bare-link or effective Gaussian proxy. The terminal contact is kept intact and independent of \(q\).

For any two allowed profiles \(q'\ge q\) the straight interpolation therefore gives
\[
 c_M\|q'-q\|_1\le \log[Z(q')/Z(q)]\le C'_M\|q'-q\|_1 .
\]
Without ordering, the original-minus-auxiliary *pressure increment* between any allowed pair is bounded by \(C_M'e^{-c'\beta^2}\|q'-q\|_1\) before dividing by \(V\). The estimate applies at every native retained-zero depth and to deterministic piecewise constant source backgrounds across any family of fine blocks. It gives a uniform signed diagonal source normalization and a mass-pressure control along a same-history interpolation. It does not give a signed Ward bracket, a connected response estimate for arbitrary extensive sources, or continuation beyond the strict angular strip.
