# Ordinary covariant-force spectator plus responding square: exact common-scale finite cancellation

This is a substantive **ordinary auxiliary common-source calculation**, using the previous covariant Maxwell force/Weyl residual and same canonical raw normalization; it is not yet a physical qP match. It gives a finite ordinary benchmark equal and opposite to the separately computed responding-current square, without fitting a counterterm to formal Q1P=0. The gauge-covariant regulator/contact and selected high source matching still have to be established as stated below.

## 1. Genuine ordinary force-reorganized source and common profile

Use the exact prior covariant current divergence, raw action derivative \(S_g'=-(DF)/4\), and full same source force IBP. In the stipulated ordinary reorganization the Wilson cubic action response is removed by the nonlinear gauge force term **before** doing radial integrals. Retain the hard sequential centered spin response, P clover-source response, and optional true background gauge-fix vertex. The genuine Weyl residual of a free spectator contributes the local current-P same-dual curvature contact, previously proved to have angular residue \(+1/9\) in common stripped units. This is the exact \(-s(g/2)\Gamma(F)\gamma_\mu[a_\mu,X]\) term, with upper curvature contact \(8 E_{10}\), opposite row0 and color+1. It is not pure gradient and is not replaced by a fitted local counterfield. Actual source endpoint and ghost/gauge-fix conventions must be carried in a real ordinary full Ward; the two gauge-fix numerical variants below test that specific background vertex only.

Use the SAME normalized ordinary Gaussian radial profile \(\hat f(\ell)/(2\pi)^4=\pi^{-2}e^{-\ell^2}\) as the previous held-source form factor, and true compatible null polynomial directions. This profile has \(f(0)=1\), first derivatives at0 zero, second derivatives at0 proportional to the Euclidean metric. The local contact residual's root derivatives within the actual null plane need at most degree2, and \(n^2=m^2=n\cdot m=0\), so no extra f derivative term occurs in this contact. This is also the case for any radial smooth profile constant at the root. The external B factor, normalized q Taylor, actual spin/color and root derivative factors are as in the previous Schwinger checker, not a separate shaped fit.

In the generic-\(\ell\) held-symbol computation omit only the Wilson cubic part of M; keep
\[
M=-K(n(b_e\cdot m)-m(b_e\cdot n))
-i\left[b_e\,k\cdot\tilde v_g+(k+\ell)(b_e\cdot\tilde v_g)\right],
\]
the genuine clover part and background gauge-fix part in common numerator notation. The optional fixed-Lorenz check omits the second term as well. Both use the same spin sequential symbols and same P source rows. At q=0 after its specified exterior d jet, the complete Gaussian monomial integration gives \(\sum_{e,\alpha}z_{e\alpha}(\theta)\lambda^\alpha(1+\lambda\theta(1-\theta))^{-\alpha-e-3}\) times \(1/(16\pi^2)\), exactly as previously derived. Do not integrate each divergent term with its own UV/IR convention.

The current Weyl contact residual is a homogeneous local one-k loop, its exact angular residue \(+1/9\). In the same common-total-Schwinger representation its radial term is \((1/9)/\lambda\) (common \(1/(16\pi^2)\)). Because the source is local and the complete degree count is marginal, there are no other radial powers in this stipulated ordinary residual. A genuinely different contact extension could add a local finite field; the computation uses the direct common Schwinger extension, not an independently tuned R field.

## 2. Exact common λ scale convergence (no arbitrary UV/IR finite parameters)

The exact checker gives the held α=−1 UV coefficient by e0,e1,e2 as \((1/6,1/9,-7/18)\), sum \(-1/9\), with or without the optional background gauge-fix vertex. This exactly cancels the local residual +1/9 in the same **total λ**. Thus near λ→0, after first grouping all θ integrals and the residual, the integrand is O(1), by the regular expansion of \((1+\lambda A)^{-\beta}\) uniformly \(0\le A=\theta(1-\theta)\le1/4\).

For the larger λ behavior, put \(\delta=1-\theta\). Each α≥0 polynomial divided by \(A^{\alpha+1}\), with its Beta factor, has at most a simple pole at θ=1 and no simple or worse pole at θ=0; the latter exact check is in the checker. Let \(r_{e\alpha}\) be its \(1/(1-\theta)\) coefficient:
\[
\begin{array}{c|rrr}
 e\backslash\alpha&0&1&2\\ \hline
0&1/6&-1/18&0\\
1&2/27&1/27&0\\
2&-1/3&0&0
\end{array}
\]
sum \(-1/9\). These numbers are the same with/without background GF. Near θ=1 write \(z(\theta)=c\,\delta^\alpha+O(\delta^{\alpha+1})\), with \(r=c B(\alpha+1,e+2)\). Substituting \(x=\lambda\delta\) gives the leading θ integral \(r/\lambda\). Error is \(O(\lambda^{-2})\) since the next moment \(\int_0^\infty x^{\alpha+1}(1+x)^{-\alpha-e-3}\,dx\) is finite and \(A=\delta(1-\delta)\). Away from endpoints the large λ powers are smaller; θ=0 has no simple pole and gives at worst O(λ^-2); α=-1 terms also O(λ^-2) from the endpoints. Thus the genuine **grouped** λ integrand after the local residual is O(λ^-2) at infinity. The full grouped integral is absolutely convergent in its common λ representation. There is no residual UV or IR log to fit. Any common bounded total-scale cut or damping tending to 1 has the same value by dominated convergence. This does not license different graph-specific cutoffs or an actual regulator which changes source vertices prior to the stated grouping.

## 3. Exact value of the grouped integral

Evaluate with a single common auxiliary \(e^{-\mu^2\lambda}\), \(\lambda\ge\epsilon\), letting \(\epsilon\to0\), \(\mu\to0\). This is a computational device for the absolutely integrable grouped total λ, not an independently chosen physical spin and gauge mass regulator.

For α=-1, the finite coefficient after subtracting −ln ε is \(-\log A-H_{e+1}\) as in the previous Gaussian note; it gives held UV finite \(1/9\) with GF, \(11/108\) without GF. For α≥0 the naive integrated rational θ expression's finite part after subtracting its actual simple pole \(r/(1-\theta)\) is \(47/216\) with GF, \(49/216\) without. But the common λ damping also determines the endpoint finite constant; ignoring it is the incorrect previous sharp θ-cut scheme.

Precisely \(F_{\alpha,e}(x)=\int_0^\infty y^\alpha(1+y)^{-\alpha-e-3} e^{-xy}dy\), with \(F(0)=B(\alpha+1,e+2)\). Near θ=1 integrate the \(r/\delta\) endpoint against \(F(\mu^2/\delta)/F(0)\). By the exponential integral and finite log moment of this beta-prime distribution,
\[
\int_0^1 {d\delta\over\delta}\,{F(\mu^2/\delta)\over F(0)}
=\log(1/\mu^2)-\gamma+H_{e+1}-H_\alpha+o(1).
\]
Indeed interchange positive integrals, \(\int_0^1e^{-\mu^2 y/\delta}d\delta/\delta=E_1(\mu^2y)\), and \(E\log y=\psi(\alpha+1)-\psi(e+2)=H_\alpha-H_{e+1}\). The mass-log difference from using \(A=\theta\delta\) rather than δ is negligible after subtracting the displayed simple pole; \(\theta\to1\) on the shrinking mass boundary, and ordinary dominated estimates on the remainder apply. Exact sum of the harmonic shifts \(r(H_{e+1}-H_\alpha)\) is \(-17/54\) in both variants.

The local +1/9 term contributes \((1/9)(-\log\epsilon-\log\mu^2-\gamma)\); the two logarithms cancel the held UV/soft logs, and −γ/9 cancels the held −γ times the sum \(-1/9\). Thus the whole stipulated ordinary spectator response, in stripped \(1/(16\pi^2)\) units, is
\[
\boxed{1/9+47/216-17/54=1/72}
\]
with background gauge-fix variation; identically
\[
11/108+49/216-17/54=1/72
\]
without that variation. The exact polynomial/Symbolic checker independently runs both variants, uses the entire actual previous held source numerator and normalized local residual, checks UV/soft cancellation and the rational constants. No finite coefficient has been selected to match a formal differential.

## 4. Comparison with the independently calculated responding-current square

The exact prior responding-square benchmark `twist-comparison-BS-qP-ordinary-square-two-mixed-lines-dec29.md` SHA256 a2f9348671ba6a6c4c490bfe1ad7abc015b1fb0c1eda778bdfd74bcfe02936d6 used the same physical raw-to-LLC conversion of P spin/curvature, three output spin fields and Qstar. Its conversion apart from s is \(-1/(32s)\); raw current amplitude in the held spectator background is \(-4s\), raw clover-to-link or remaining gauge factor 4, and two raw stripped covariant vertices \((g/2)^2\). Product of these common factors is \(+g^2/8\). This is also the common normalization of the local residual (we already included its relative factor2 from the exact F-F contact). Thus this ordinary common-scale spectator ledger gives
\[
+\frac{g^2}{8}\frac1{16\pi^2}\frac1{72}
=+\frac{g^2}{9216\pi^2},
\]
precisely opposite the previously independently computed responding-current square \(-g^2/(9216\pi^2)\). The square's radial source dependence uses \(\int_0^\infty f'(r)dr=-1\), common raw unit and compatible Weyl moments; Gaussian radial f has the same normalization. It did not require this spectator finite-contact coefficient as input. This is a substantive independent **ordinary auxiliary cancellation**, not a new assumed contact or a target-based finite fit.

## 5. Exact boundary of this progress

The force reorganization, local current Weyl contact and common-total-scale convergence are genuinely computed in the declared auxiliary ordinary source. The conclusion is that these two identified grouped ordinary contributions cancel within that prescription, robust to including/removing the specific background-gauge-fix vertex. It is NOT an assertion that every canonical proper forest/contact and source/endpoint diagram has already been identified with these two groups. In particular:
- the full same-source gauge/ghost/longitudinal and external-normalization Ward, including the actual P covariant proper recipient and any same-weight R/A1 mixing, must justify that the stipulated complete held group represents the original physical ordinary source (no arbitrary changed residue);
- the common-total-scale cutoff is introduced after the ordinary force/source algebra. A genuine background-covariant kinetic regulator may have vertex/collared source responses before such grouping. Earlier separate regulator experiments show they cannot simply be omitted. Derive the actual original ordinary distributional extension or show its difference from this grouped finite integral is a true matched lower/covariant source term;
- the actual selected adjoint-overlap high source is not this Gaussian ordinary program. Its current S/T normalization and derivative/profile, true relative FE/contact, complete actual weak-grade receiver/Gram, nonlinear current and outer source/guard alignment remain.

Therefore this is a rigorous auxiliary finite cancellation and a strong ordinary target, not yet the sought physical coefficient, a complete ordinary scheme-independence theorem, raw Q2 matching or a d2 survivor comparison. No score.
