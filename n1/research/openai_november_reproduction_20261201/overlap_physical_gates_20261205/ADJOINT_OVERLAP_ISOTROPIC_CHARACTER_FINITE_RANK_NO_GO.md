# Exact isotropic Wilson character averaging does not cure a retained resonance

This supplies two precise no-go results for using compact harmonic expansion and fixed physical terminal rank alone. First, r does not bound the angular representation content of the actual canonical top or Pf/top. Second, even a fully isotropic Wilson Gram with an explicit positive character kernel can drive the actual canonical conditional ratio to zero if the physical apex is resonant. These are conditional compact histories with original AP, adjoint overlap and Gaussian contact, not a claim about nonresonant ambient fields.

## True finite-rank contact is not a finite-character angular polynomial

On the exactly flat temporal toron with one retained root \(b=N,r=12\), ADJOINT_OVERLAP_FLAT_TORON_EXACT_HAAR_SCHUR_PHASE.md gives the actual normalized canonical phase density at fixed holonomy in the large-N limit, up to a phase-independent positive constant:
\[
 T_b(\alpha)/|\operatorname{Pf}CD(U_0)|
 \longrightarrow \tfrac1{64}G(\alpha)(\cos^2\alpha+4M^2\sin^2\alpha)^2,\qquad
 G(\alpha)=\prod_{n\in\mathbb Z^3\ne0}
 \left(\frac{\cosh(2\pi|n|)+\cos2\alpha}{\cosh(2\pi|n|)+1}\right)^2 .
\]
This is the repository's finite-noise canonical top, not bare matched compression; b, \(Q_b\) and all Gaussian volume factors are fixed as in that proof. The product converges uniformly on compact **complex** \(\alpha\) sets, since the nontrivial summands differ from 1 by \(O_{\alpha\in K}(e^{-2\pi|n|})\). It is a nonzero entire periodic function with infinitely many distinct zeros modulo its real period, e.g. \(\pi/2+i\pi|n|\). Multiplying by the displayed finite trigonometric factor cannot remove them. A finite character sum for an SU(2) class function is a finite Laurent polynomial in \(e^{i\alpha}\), with only finitely many zeros modulo period. Thus the actual canonical top functions cannot have a character-degree bound depending only on r throughout the fine cutoff sequence: their verified uniform real limit would lie in that same finite-dimensional character span, contradicting the complex zeros. The canonical Pf/top limit itself, \(64\cos^4\alpha/(\cos^2\alpha+4M^2\sin^2\alpha)^2\), has actual complex poles for the physical M=1 and similarly rules out a fixed truncation even in the relative ratio (apart from the exceptional M=1/2 algebraic specialization). Finite r bounds degree in the **contact strength t**, not in angular representation frequency.

## Exact isotropic Wilson kernel and surviving representation scale

Let the actual Wilson Gram be \(K=\lambda R_*^{-1}\), \(\Omega_*\) a chosen lift and \(\kappa=\beta\lambda\). Translate the holonomy by \(\Omega_*\). The resulting genuine normalized compact angle kernel is central,
\[
 e^{\kappa\operatorname{Tr}\operatorname{Ad}(g)}dH(g),
 \quad \operatorname{Tr}\operatorname{Ad}(g)=1+2\cos2\alpha,
 \quad dH_{\rm class}=(2/\pi)\sin^2\alpha\,d\alpha.
\]
In spin j for integer \(j≥0\) the unnormalized character integral is exactly
\[
 e^\kappa\,[I_j(2\kappa)-I_{j+1}(2\kappa)].
\]
Use \(\chi_j=\sin((2j+1)\alpha)/\sin\alpha\) and the product-to-sum formula against the exact Haar class density. Half-integer channels vanish by adjoint center-evenness. Thus the normalized convolution multiplier is the same Bessel difference divided by \((2j+1)(I_0-I_1)\). It is strictly positive: using the integral representation of \(I_j\) against \(e^{xt}(1-t^2)^{j-1/2}\) on [-1,1], integration by parts gives \(I_{j+1}/I_j\) equal to the mean of t in that probability law, strictly between zero and one for x>0. This formula is about the **base Wilson law**; it does not replace Pf or top with a character.

The multiplier has a resolvable large-\(\kappa\) scale: for \(j/\sqrt\kappa\to c\), it tends to \(e^{-c^2/4}\). To see this directly, Laplace scale each center by \(x=\sqrt\kappa\min(\alpha,\pi-\alpha)\); the normalized radial law tends to a multiple of \(x^2e^{-4x^2}\,dx\), and \(\chi_j/(2j+1)\) tends to \(\sin(2cx)/(2cx)\) and is bounded by 1. The resulting three-dimensional Gaussian radial characteristic factor is \(e^{-c^2/4}\). Hence positive compact angular convolution does not suppress all but finitely many modes uniformly: on thermal \(\kappa\asymp N^3\) it transmits spin labels of order \(N^{3/2}\). This alone proves no useful lower of actual Pf/top.

## Actual isotropic seam whose true top-weighted canonical ratio vanishes

For a precise combined control take \(\Omega_*=i\sigma_3\), \(R_*=\operatorname{diag}(-1,-1,1)\), in temporal tree gauge with aligned relative wraps. At last time slice let direction-i spatial links be \(\exp(iu_N\sigma_i)\); at first slice let them be \(\exp(iu_N (R_*^{-1}e_i)\cdot\sigma)\). In the interior interpolate the sign of each of the first two link directions smoothly between endpoint values, leaving the third static. Take \(u_N=\epsilon_N/N\), \(\epsilon_N=(\log N)^{-1/4}\). These are genuine nonstatic, spatially noncommuting weak profiles; all plaquettes stay in the fixed hard-admissibility plateau at large cutoff, with interior curvature \(O(\epsilon_N/N^2)\). At the common angular resonance every seam plaquette is identity. The constant spatial directions give exactly \(K=N^3\sin^2u_N\,R_*^{-1}\), so the Wilson part is exactly the positive class kernel above, \(\kappa\asymp N(\log N)^{1/2}\). No ad hoc angular penalty is added.

Use the previously proved true cap pressure estimate of ADJOINT_OVERLAP_WEAK_TV_PRESSURE_FULL_RANK_ONE_COSET.md: in uniform temporal angular gauge all fields are weak \(O(N^{-1})\) with link total variation \(O(N^2)\), so at \(\mu=L_0/N\) the capped pressure differs from free AP by at most CN uniformly over angles. The actual rank-r contact gives \(T_b≤C\widetilde F_\mu\). In a fixed small angular ball near \(\Omega_*\), the genuine shifted \(F=D+tP_b\) has inverse norm ≤CN by comparison with the flat AP-canceling toron: its eight exact charged zero modes are retained and shifted by t; on their complement use the accretive Woodbury inverse and physical AP nonzero-mode gap. The original root paths telescope under the actual link perturbation, so \(Q_b-Q_{b,*}=O(\epsilon_N+d)\) at angular distance d. The true determinant-relative cap estimate of ADJOINT_OVERLAP_NONSTATIC_SEAM_RESONANCE_TOP_OBSTRUCTION.md then gives \(T_b≥c\widetilde F_\mu\) there, not a raw vacuum lower.

With \(\delta_N=(\log N)^{-1/8}\), the Wilson action loss outside the \(\delta_N\)-ball is at least \(c\kappa\delta_N^2\asymp N(\log N)^{1/4}\), dominating the two genuine \(O(N)\) pressure errors. Comparison to a fixed fraction inner ball of Haar volume \(\asymp\delta_N^3\) therefore gives true top-weighted exterior probability o(1). The original terminal \(D_b=c_b^{-1}(I-tQ_bF^{-1}Q_b^\dagger)\) differs in its same labeled retained space from the exact flat resonant terminal by \(O(\epsilon_N+\delta_N)\). Its eight retained near-zero singular values force \(|\operatorname{Pf}CD|/T_b=|\operatorname{Pf}CD_b|\le C(\epsilon_N+\delta_N)^4\) in this ball; elsewhere use the original uniform fixed-rank canonical upper. Consequently the true **normalized** conditional absolute vacuum/top ratio tends to zero. All Pfaffian minors remain the actual original Gaussian source, and no angle integrals over nonphysical weights were substituted.

This counterexample rules out obtaining a conditional lower merely from an isotropic-positive Wilson character kernel, exact Haar disintegration and finite terminal rank. It does not disprove a lower at an apex that is itself certified nonresonant in the actual retained operator, nor any ambient claim; such a result still needs physical source spectral/pressure input. No score change.