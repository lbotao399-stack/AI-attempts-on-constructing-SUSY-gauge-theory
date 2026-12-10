# Compact native overlap rays: an all-orders soft determinant bound

Fix an actual admitted AP adjoint overlap field as center and a holomorphic local link ray changing only \(k\ge1\) fixed links, with derivatives bounded in sup-link norm and a uniformly gapped Wilson kernel at the real center. Extend the represented links and their inverses holomorphically along the ray. Put \(A=\Gamma_5D\). Let \(P=1_{\{|A(0)|\le u\}}\), \(Q=1-P\), \(r=\dim_{\mathbb C}P\). On \(|z|\le R\le c u\) with a sufficiently small constant \(c\) (and \(u\le1\)), \(H(z)=QA(z)Q\) has inverse at most \(2/u\), and the exact low determinant is that of
\[
 S(z)=PA(z)P-PA(z)QH(z)^{-1}QA(z)P.
\]
This note bounds the whole holomorphic disk, not just the first Taylor coefficient. It is an obstruction to deriving a witness by **small support alone**, not a statement about typical native low rank.

Set \(E(z)=A(z)-A(0)\). The finite-range sign-kernel binomial expansion at the common real Wilson gap uses \(I-W(z)^2/C_0^2\) with norm bounded strictly below one throughout a small fixed disk, by continuity in the sup-link operator norm. Truncate at order \(L\). Each term of the difference of the truncated polynomials is a telescoping product containing a difference \(W(z)-W(0)\) on one of the edited links. Thus the finite difference has both rows and columns in a union of \(O(L)\)-balls about those links, of rank at most \(Ck(1+L)^4\). The true difference's omitted tail is \(O(|z|(L+1)q^L)\) for some fixed \(q<1\): subtract each term before estimating and use the geometric series of derivative bounds. The singular-value approximation principle therefore gives
\[
 s_j(E(z))\le C|z|\exp[-c_1(j/k)^{1/4}],
\]
by adjustment of constants also for the first \(O(k)\) singular values. This is uniform over the complex disk, not a real perturbative expansion.

Because \(P A(0) Q=0\), the change of the low Schur block is \(P E(z)P-P E(z)QH(z)^{-1}QE(z)P\). Each compression inherits the singular bound, and for the second term one bounds one \(E\) in operator norm, using \(|z|/u=O(1)\). The singular-number inequality for a sum, at indices up to a factor of two, yields
\[
 s_j(S(z)-S(0))\le C|z|\exp[-c_2(j/k)^{1/4}].
\]
In particular, if \(\|PA(0)P\|\le a\), write \(G_P=P(A(0)^2+\lambda_*I)^{1/2}P\); the normalized low determinant satisfies for every \(|z|\le R\)
\[
 |\det_P(S(z)G_P^{-1})|
 \le \prod_{j=1}^{r}\frac{a+C R e^{-c_2(j/k)^{1/4}}}{\sqrt{\lambda_*}}.
\]
The tilted denominator \(G_P\) here is the one at the original actual positive-regulator fiber, not a surrogate measure. At a separated exact kernel \(a=0\) the resulting negative log cost is at least
\[
 c_3 r(r/k)^{1/4}-r\log(C R/\sqrt{\lambda_*}).
\]
Thus if this explicit cost is extensive, no point in this compact-ray disk can give a subextensive low determinant loss, even at higher order. For a near-zero block the first displayed product records exactly how its center width \(a\) caps that obstruction. The hard determinant estimate is bounded above by \(\exp(C k R/u)\) relative to its physical center normalizer and cannot conceal an extensive soft loss when this hard budget is subextensive.

This is a deterministic test for a coherent spectral block on native fibers. The original positive law still needs a quantitative **upper** on the low determinant witness cost on enough exteriors; neither exact-kernel rank on typical exteriors nor a pressure lower follows from this bound. Distributed edits, small marked low dimension and multiband elimination remain possible. No score change.
