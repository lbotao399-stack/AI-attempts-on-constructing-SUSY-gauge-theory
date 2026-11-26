# Support-local separator test for one-Schur × one-score after exact restoration

This is conditional quantitative bookkeeping for [the actual pinned W5 Schur-score formula, Eq. (26)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L415-L495), not evidence of mixing in the physical tagged law. It complements [the exact signed restoration control](hit_restore_normalization.md).

## Restore joint moments before any locality estimate

Use a fixed base field, frozen body/tags and the **same original denominator**. If its supplied local flag identity is \(1=1_G+1_A+1_B-1_{A\cap B}\), restore every unnormalized coefficient, including the zero-mark mass, before forming normalized moments. This identity admits overlap and does not assert that the four flags are separate normalized laws. Retain each supplied original flag dependency: for example the overlap term keeps the union of the \(A\) and \(B\) reads even if two terms cancel numerically. If the actual restore has additional copies/signs, use that literal identity instead; the four terms here are not an alternative physical construction.

Write \(F\) for the selected complete Schur coefficient, \(S\) for the selected local ordered noise score, and \(K\) for the direct derivative/contact where appropriate. The connected first mixed response is
\[
 {\cal R}(F,S,K)=\mathbb E_P K+\operatorname{Cov}_P(F,S)
\]
under the restored **original** positive tagged probability \(P\). Gauges, ordered source operations and actual signed amplitudes are accounted for inside these coefficients; no independent positive probability is assigned to a signed restoration row.

## Conditional finite-range reduction

Assume separations and sigma fields are computed from the **actual** complete reads, including flags and tags if the intended reduction refers to an individual restoration row. For a tested real scalar coefficient, suppose a separator sigma field \(\mathcal S\) gives conditional independence between the \(F\) and \(S\) read families *under the restored original law*. Then the covariance reduces exactly to
\[
 \operatorname{Cov}_P\big(\mathbb E_P[F\mid\mathcal S],
                          \mathbb E_P[S\mid\mathcal S]\big).
\]
With essential oscillation bounds \(u_F, u_S\) on those two conditional expectations, the resulting absolute covariance is bounded by \(u_Fu_S/4\), by Cauchy–Schwarz and the elementary interval variance bound; the constant is sharp for two equally likely separator values with aligned means. If conditional independence is only approximate, add the independently certified numerical bound \(\mathbb E_P|\operatorname{Cov}_P(F,S\mid\mathcal S)|\). In particular, finite dependence of the conditional expectations on their separator distances would give zero beyond that range **only if** the residual conditional covariance and \(K\) are also zero there. Ordinary local factorization given the separator is not enough.

E.g. verified bounds \(u_F\le U_F e^{-\ell d_F}\), \(u_S\le U_S e^{-\ell d_S}\) give \((U_F U_S/4)e^{-\ell(d_F+d_S)}\), which is a bound for the actual mixed coefficient with no denominator discarded. Independently enclose the contact jet \(K\) and any off-separator remainder. A scalar result must be obtained for every projected *original* coefficient or block needed in the norm, then summed with inherited source weights; it is not a bound on all Grassmann or noncommuting ordered jets just because a scalar example passed. For jet-level strengthening, require the same envelope for the actual ordered derivatives (using the pinned unshuffle and anchor rules), or prove an analytic collar majorant for the particular differentiated coefficient with an enclosed, nonvanishing common denominator and recover only those ordered coefficients by Cauchy. Do not apply conditional independence proved on a real base to a deformed complex law without evidence.

## How a localized number could pay one rooted sector

Suppose the true label table, or a separately proven equivalent fixed-support expansion, assigns these mixed coefficients to original-label occurrences. This premise is external to the covariance estimate. At each true root \(x\), assume the directly measured hit multiplicity of candidates at distance class \(d\) is at most \(M(d+1)^3\), their fixed covers obey \(C_i\le C_0+c d\), and a uniform **complete** per-label price (including derivative, weights and contact) is \(b_{i,11}\le P_0e^{-\ell d}\). Then at prescribed input exponent \(a_{\rm in}\), including applicable reserves,
\[
 \gamma_{11}\le M P_0e^{a_{\rm in} C_0}
               \frac{1+4q+q^2}{(1-q)^4},
 \qquad q=e^{-(\ell-a_{\rm in}c)}<1.
\]
This follows by the exact sum of \((d+1)^3q^d\); finite-range inputs simply use the corresponding finite sum. If data count only label origins, this is not the same as Hit: supply the origin-to-Hit conversion and separate reserve. Also \(P_0 e^{-\ell d}\) must bound individual final coefficients **before** any cancellation across distinct actual labels. A small sum of signed Schur/score responses does not supply these local prices. Real inputs needed: original normalized tagged law and signed inverse/copy list, actual separating sigma fields, numerical conditional-comparison and contact bounds, full-support reach and root incidence, coefficientwise jets and their available reserves.

## Exact controls

- Under a two-valued shared separator, conditionally independent sites have conditional means \(B/3\) and \(B/5\). Their conditional covariance is zero, but original covariance is \(1/15\), attaining the oscillation product bound. Omitting separator influence misses this exact response.
- Two independent signs in the original law have zero mixed covariance. A gate selecting equal signs depends on **both** sites: cutting with the *same original* denominator leaves a mixed coefficient \(1/2\); separately renormalizing the good sector gives 1. For \(A\) the whole unequal-sign event and \(B\) one of its joint outcomes, signed restoration \(G+A+B-AB\) restores zero; omitting its overlap row gives product numerator \(-1/4\). A local estimate valid for the original law cannot be applied to the cut law with the flag dependency removed.

Reproduce `python3 hit_separator_bridge.py` (exact rational atom sums). No physical mixing estimate, marked-sector Hit row, or verified W5 activation is claimed.
