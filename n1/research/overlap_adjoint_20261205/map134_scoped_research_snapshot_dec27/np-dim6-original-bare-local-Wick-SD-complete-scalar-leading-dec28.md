# Original bare local Ward/Wick limit and complete gauge scalar compensation

Signed /root/np_coefficient_rg, Dec28. This strengthens the integrated cofactor parametrix in np-dim6-original-bare-overlap-full-Hessian-scalar-free-limit-dec28.md to the fixed bare local four-letter neutral color sources and adjoint gauge source-square. It uses the actual original Common absolute m-slot/one-flag law (blob12bdbf486f0432f8c14c37b4f4e2107536bf0b27 Eq(1), fixed retained t,d) and exact original Words72170af… Eqs(2),(3) to undo centered contacts before bare fermion SD. No new fit, no conditional massless inverse. Cutoff first at fixed selected d, original volumes afterwards. This is an actual microscopic ordinary weak limit, not the physical \(\Phi_0\) limit of separated continuum fields or its renormalized scalar.

## 1. Absolute raw word and exact original fermion equation

Use \(\mathcal G_{i_1\ldots i_m}(U)=\int\lambda_{i_1}\cdots\lambda_{i_m}e^{\mathcal B}d\lambda\), even fixed m (here m≤16 suffices). All original centered contacts and field phases come from the **complete** word conversion, not independent half-forms. Words(3) and the original absolute bound imply \(Z^{-1}\int|\mathcal G|\le C_{t,d,m}Y^{m\epsilon}\), \(Y=x_N,\epsilon=10^{-9}\). A single original flag adds \(e^{-S_N^{3/2}}\). If one slot at w is far from every other slot, every nonzero raw-to-centered contact term retains that slot (the deleted pairs are on-site); the same bound then gains at least
\(\min(M_{t,N},1+\operatorname{dist}(w,\{i_2,\ldots,i_m\}))^{-p}\) with p=3/2−ε. This is the exact gain from its own factor in the retained absolute law; no use of a false m-global separation. Gauge-dependent bounded spin-color frames may be retained in the same absolute bounds.

Let \(\mathcal G_\varnothing=p_0\). With the original positive exponent \(\mathcal B=\lambda^T CD_U\lambda/2\), the left Berezin derivative of \(\lambda_{i_2}\cdots\lambda_{i_m} e^\mathcal B\) gives the exact undivided recurrence
\[
 \sum_j(D_U)_{ij}\,\mathcal G_{j\,i_2\ldots i_m}
   =-\sum_{k=2}^m(-1)^{k-2}(C^{-1})_{i\,i_k}
                        \mathcal G_{i_2\ldots\widehat{i_k}\ldots i_m}.
 \tag{1}
\]
The sign follows because the differentiated word of length m−1 is odd; moving the linear derivative of the exponent to its left gives the second minus. For m=2 this is the previous exact cofactor equation. It holds at every rank and preserves all accidental and topological zero-mode saturation; no D inverse on the actual gauge field.

## 2. Actual local Wick comparison at a fixed microscopic cluster

Take a weak local patch of radius \(R=\lfloor Y^{1/7}\rfloor\) about the source, exactly as in the earlier metric/cofactor notes. The original single-flag estimate and finite patch union give failure cost \(C_{t,d,m}R^4Y^{m\epsilon}e^{-S_N^{3/2}}\). On the good event use the fixed local axial tree gauge so each link is within \(\eta=C R^2\tau_N\) of flat, \(\tau_N=Y^{-1/2}S_N\); no global weak-gauge assumption. Let the measured slots be in the inner neighborhood R/16 (in particular any fixed microscopic cluster). The same free inverse \(D_0^{-1}\), AP dyadic bound \(C(1+d)^{-3}\), and local parametrix \(Q_R=D_0^{-1}\chi_R\) give
\[
 Q_R D_U'=\delta_x+E_{\rm bd}+E_{\rm field}.
\]
The annular boundary piece has norm O(1) on \(d(x,w)\sim R\), and the rest is a polynomial R times exponential tail. Pair it with the actual single-far-slot gain in §1, retaining the contact rule. Its normalized absolute error is bounded by \(C Y^{m\epsilon}R^{-p}\) (plus exponential).

For the field piece, improve the crude row estimate: the pointwise uniform envelope for \(D'_U-D_0\) on good patch gives
\[
 |E_{\rm field}(w)|\le C(\eta+e^{-cR})\sum_{z\le R/2}
 (1+d(x,z))^{-3}e^{-c'd(z,w)}.
\]
After the absolute word bound for the first slot on every retained raw-to-centered term, pair this with
\(\min(M_{t,N},1+\operatorname{dist}(w,\{i_2,\ldots,i_m\}))^{-p}\).
The latter is dominated by the sum of the m−1 distance kernels plus \(M_{t,N}^{-p}\). The convolution of \((1+d)^{-3}\) and a translate of \((1+d)^{-p}\) is uniformly bounded: use Hölder on the discrete four-torus with exponents a=7/5 and b=7/2, so \(3a>4\), \(pb>4\); the intermediary exponential kernel has bounded row sum. The cap term costs at most \(CR M_{t,N}^{-p}\) and is negligible. The bound holds also when some of the other slots are mutually coincident. Thus the field error is \(C_{t,d,m}Y^{m\epsilon}(\eta+e^{-cR})\), rather than \(R\eta\). The key is to apply the actual individual distance factor **before** summing the envelope. The estimate uses sum of pointwise suprema over the good event, no unjustified interchange of a random row norm with an absolute coefficient integral.

Multiply (1) on the left by Q_R. Since the other slots lie in the cutoff plateau, its RHS consists exactly of the free pair coefficients \(-D_0^{-1}C^{-1}\) times the original words with those two slots deleted. The above actual errors tend to zero. Induct in m starting with \(p_0\), noting the free pair coefficients are uniformly bounded by the free AP estimate. The result, for fixed m≤16 in these same gauge frames, is
\[
 \boxed{\ \sup_{i_1,\ldots,i_m\,{\rm inner}}
  Z^{-1}\int
 \left|\mathcal G'_{i_1\ldots i_m}(U)-p_0(U)\,W^0_{i_1\ldots i_m}\right|d\mu
 \le C_{t,d,m}Y^{m\epsilon}
  \left(R^{-p}+R^2\tau_N+R^C e^{-cR}+R^4e^{-S_N^{3/2}}\right)=o(1).\ }
 \tag{2}
\]
Here \(W^0\) is the original free AP Wick word, with the exact raw phase/normalization, and on the failed event use the one-flag union for the absolute word plus the positive p0 probability; choose any frame there. The recursion proves absolute convergence, not factorization of inverse ratios pointwise. With R=Y^(1/7), the displayed bound is \(Y^{-3/14+m\epsilon+o(1)}\), in particular \(O(Y^{-1/5})\) for the fixed m≤16 after delay. This is an actual elementary local bare estimate; not a theorem on physical external separations or arbitrary renormalized sources.

## 3. Original neutral bare four-letter and gauge adjoint source-square

Restore the **whole** centered source conversion of Words on the actual bare on-site four-letter color polynomials \(A_6=(\operatorname{tr}M)(\operatorname{tr}\bar M)\) and \(B_6=\operatorname{Tr}(M\bar M)\) in the companion notation. The centered free same-site two-letter covariance is proportional to \(D_0^{-1}-1=-i\gamma\cdot\sin p/(W+b)\), whose normalized AP momentum sum vanishes by p↦−p, with no unpaired zero mode. Hence every centered on-site free four-letter Wick value vanishes. Equation (2), with the genuine contact restoration, proves
\[
 |\omega_{d,N}(A_{6,{\rm bare\ centered}})|+
 |\omega_{d,N}(B_{6,{\rm bare\ centered}})|\le C_{t,d}Y^{-1/5}
\]
at each fixed selected physical volume. These are the literal unscaled bare color probes, not the dimension-six renormalized one-point. Multiplication by \(a_N^{-6}\), before the required physical scalar records, would destroy the bound; no mistaken continuum assertion.

For the original gauge source \(j_i=d_i\mathcal B=\lambda^T C(d_iD_U)\lambda/2\), its square is the complete quartic polynomial at the same link. The actual admitted gap gives a uniformly exponentially localized coefficient envelope for \(d_iD_U\), and the weak-patch comparison gives the pointwise difference envelope \(C(\eta+e^{-cR})e^{-c'(d(v,\ell)+d(w,\ell))}\). Retain all original uncentered λ slots and their complete contact conversions; apply (2) on the inner patch and the original crude absolute word bound to outer exponential tails or bad flags. It follows that the original actual normalized scalar \(\omega_{d,N}(j_i^2)\) tends to its ordinary free local Wick value. No conditional division on nonzero index or accidental-zero strata is used. Translation covariance/absolute convergence and AP free fixed-offset convergence give the same free infinite-cover value for each fixed physical period d, hence on subsequent selected volumes.

For orientation, at actual free U=1 the first Pfaffian score \(s_i=\frac12\operatorname{Tr}(D_0^{-1}d_iD_0)\) vanishes because the free covariance is color diagonal and the one adjoint generator traceless. Hence in finite free units the square value is
\[
 j_{*,i}^{(2)}=-\frac12\operatorname{Tr}(D_0^{-1}d_iD_0D_0^{-1}d_iD_0).
\]
It is the ordinary connected free trace, not a sign assertion. The trace is absolutely finite on the infinite cover by localization at the link and (2). This is compatible with the previously exact leading canonical adjoint-current Fierz direction but not a replacement for the complete physical source receiver/identity compensation.

## 4. Exact actual gauge scalar compensation at the bare weak limit

The companion complete overlap Hessian scalar tends to \(h_{*,i}=\frac12\operatorname{Tr}(D_0^{-1}d_i^2D_0)\) (or sum over colors). The original undivided Haar SD then *determines the leading compensated gauge scalar*, without differentiating or dividing the actual collar by itself:
\[
 \lim_{N\to\infty}Z^{-1}\int e^{\mathcal B} d_i^2w_g
     = j_{*,i}^{(2)}+h_{*,i}
     =\left.d_i^2\log\operatorname{Pf}(CD_U)\right|_{U=1,{\rm free\ units}} .
\]
This last notation means the infinite-cover limit of that finite AP trace. The original Wilson/collar Hessian and gauge-force-square pieces may each grow with the bare inverse coupling, but their **actual combined** undivided scalar is constrained by the original massless measure and the finite free trace. This is a true new microscopic scalar supplier, not a bare positivity guess.

All limits are cutoff-first fixed d, then selected volumes; constants are not asserted uniform in d before the first limit. Physical \(\Phi_0\) and the two original uncentered dimension-six means require the cutoff-first fixed physical cluster expansion, all original scalar records (including the above ordinary bare contributions), actual high receiver and fixed-reference inverse. The weak bare rate in (2) says nothing about the residual at order \(a_N^6\). Thus no nonzero vacuum finite part or flat qO term, no grade.
