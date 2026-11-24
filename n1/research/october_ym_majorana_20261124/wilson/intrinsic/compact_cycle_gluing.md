# Haar marginalization and intrinsic analytic cycle coefficients of the actual compact block

Wilson–Majorana C13, first averaged compact block. Human operator Li Botao. Research author OpenAI Codex. Keep all original fields, normalized Haar integrals, the 81 transported paths, the signed bare mass interval and the scalar Majorana orientation of the source. [Normalized kernel, equations (1)–(4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md) · [Lifted fine Majorana integral, equation (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage30_20261124/wilson/exact_blocking.md)

## Exact canonical marginals

For an edge set \(S\) let \(Z_S(V_S,\chi,\eta)\) be the original blocked density integrated in all *coarse gauge links* outside \(S\) with their normalized Haar measures. No retained or original Grassmann coordinates are integrated in this definition. By the gauge kernel's unit integral, the exact full Berezin identity gives

$$
Z_S(V_S,\chi,\eta)=3^{-6V_c}\int dU\,
       e^{-S_W(U)}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}
       \exp\!\left[-\tfrac12\chi^TCD'\chi+
         \sqrt3\eta^TFGQ^\dagger\chi-
         \tfrac12\eta^TFGC^{-1}F^T\eta\right]\!
       \prod_{e\in S}K_e(V_e,U).                                \tag{1}
$$

Here \(L=D_W+Q^\dagger Q\), \(G=L^{-1}\) and \(D'=3-3QGQ^\dagger\) are the original matrices. Any overall gauge-independent physical partition normalization multiplies every \(Z_S\) equally. At zero sources \(Z_\varnothing\) is positive: the full lifted real Pfaffian has the fixed positive orientation and a uniform gap throughout \(|m|\le1/2592\). The finite-volume probability measure on the fine fields in the following estimates is the scalar integrand of (1) divided by precisely that \(Z_\varnothing\). All fine compact configurations and spin signs enter it. [Lifted gap](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md)

At zero sources define the nonempty marginal-log coefficient of a finite edge set \(S\) as

$$
\sum_{T\subseteq S}(-1)^{|S|-|T|}\log[Z_T(V_T,0,0)/Z_\varnothing(0,0)].
                                                                    \tag{2}
$$

On the finite lattice summing (2) over all nonempty \(S\), then adding the scalar \(\log Z_\varnothing\), gives the original full scalar log by inclusion-exclusion. Each real coefficient depends only on its listed edges, is gauge invariant including at their endpoints, and is defined on *every* real compact background. No exterior links are fixed to the identity. For any forest \(T\), the ratio in (2) is identically one: a scalar invariant on a forest is constant under independent vertex gauges, and Haar projective consistency fixes its value. More generally any set with a dangling edge has zero coefficient in (2), by eliminating that leaf in both terms paired by toggling the edge. A simple cycle \(C\) therefore has the exact coefficient \(\log[Z_C/Z_\varnothing]\). It is a function of its own links only.

## Exponential suppression with all link Taylor coefficients

Let \(\ell\) be the length of a simple cycle, including cycles winding around a torus, and \(t=4\kappa/g^2>0\) the original kernel parameter. For each fine field separately write \(K_e=c+D_e\), where \(c=e^{-2t}\). The real quaternion path average has operator norm at most one. The normalized kernels obey \(c\le K_e\le e^{2t}\); hence \(D_e\ge0\) and its Haar integral equals \(1-c\). Both the fine field and the true normalization can vary arbitrarily between edges.

Use the existing Pauli chart \(V_e\exp(i z_e\cdot\sigma/2)\) and the sum of absolute Taylor coefficients weighted by radius \(s\) in each of the three complex coordinates. The nonconstant coefficients of a single kernel have norm at most

$$
B(s)=e^{2t}\left\{\exp[t(e^{3s/2}-1)]-1\right\}.
$$

Indeed the exponential of the Pauli matrix has its nonconstant coefficient norm at most \(e^{3s/2}-1\). The normalized trace against the path mean has absolute value bounded by the matrix norm, the kernel denominator is independent of the coarse variable, and multiplication by the real kernel contributes at most \(e^{2t}\). Constant left and right group rotations, as well as reversed edge orientation, preserve this estimate.

For fixed real fine field \(U\), average the product of the edge kernels over independent gauges at the vertices of the cycle, replacing each complex probe by \(h_x V_e\exp(i z_e\cdot\sigma/2)h_y^{-1}\). The full fine expectation of this vertex average equals the original \(Z_C/Z_\varnothing\), by gauge invariance of its scalar integrand and change of its fine variables. This equality extends holomorphically from real probes. Expand the gauge average using \(K_e=c+D_e\). On every proper edge subset the selected \(D_e\)'s form a forest. Integrating a leaf gives exactly \(1-c\), independently of its neighbor and of the complex perturbation. The latter identity follows first for real charts by Haar invariance, then for complex charts by analyticity. Thus the sum of all terms missing at least one edge is \(1-(1-c)^\ell\).

For the complete cycle, bound one edge in coefficient norm by \(e^{2t}+B(s)\) and integrate the remaining path from its leaves. At each surviving edge the coefficient norm is at most the *real* \(D_e\) at those gauges plus \(B(s)\); positivity of the real remainder is essential. The leaf integrations now cost at most \(1-c+B(s)\) each. The estimate holds uniformly in the actual fine fields before averaging with their exact normalized probability measure. For \(B(s)\le c/2\) this proves

$$
\left\|Z_C/Z_\varnothing-1\right\|_s
\le (1-c)^\ell + (e^{2t}+c/2)(1-c/2)^{\ell-1}.                \tag{3}
$$

In particular large cycles have an intrinsically supported analytic logarithm, bounded by twice (3) once the right side is at most \(1/2\). The constant term in (3) includes all contributions from the dependence of the real normalized compact law on the prescribed coarse links.

For completeness choose an integer \(L_0\ge1\) so (3) is at most \(1/2\) for \(\ell>L_0\). Shrink \(s>0\) further until

$$
B(s)\le \min\left\{c/2,\frac{c^{L_0}}{2L_0(e^{2t}+1)^{L_0-1}}\right\}.
$$

For \(\ell\le L_0\) the real scalar ratio is at least \(c^\ell\); the sum of its nonconstant coefficients is bounded by \(\ell(e^{2t}+1)^{\ell-1}B(s)\) by telescoping the product in (1). Thus its complex real part is positive throughout every such chart and its complete log coefficient norm is at most \(2tL_0+\log2\). Long cycles obey the same positive-real-part property by (3). The principal logarithms consequently agree on chart overlaps, and every coefficient in (2) for a simple cycle is a single intrinsic analytic function. The constants and radii are uniform in the volume, the real center and the signed bare mass interval, at fixed \(t\).

## Source and summability scope

For any integrable gauge-invariant scalar insertion \(A(U)\), multiply (1)'s scalar fine integrand by \(A\). The same argument bounds the difference between its cycle marginal divided by the original \(Z_\varnothing\) and its unchanged fine expectation by \(\mathbb E|A|\) times (3). This includes complete conditional singlet source coefficients whenever their original endpoint contractions make them individually gauge invariant. Open color endpoints require a marked vertex integration; no bound for a general marked vertex follows by the leaf scalar identity. Formula (1) itself keeps the entire source polynomial.

For disjoint sets of cycles the different conditional vertex averages still share the correlated physical fine measure. The corresponding connected terms need a bound in their separation. The number of possible cycles through a cell also grows with their length. The rate in (3) at fixed \(t\) does not control their full rooted sum at the weak couplings in C13, and tends to zero as \(t\) grows. The proof establishes actual-law analytic gluing of individual simple-cycle marginals, not a full C13 logarithm.
