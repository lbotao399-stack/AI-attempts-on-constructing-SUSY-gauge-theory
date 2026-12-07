# Exact time-slice four-gluino saturation in the original massless measure

The main [chiral bilinear separation law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/chiral_bilinear_separation_law.md) already establishes the nonnegative mixed source formula, minimal smooth charge-one sectors and positive pressure-normalized coefficients for fixed open four-dimensional masks on its calibrated sequence. Do not reannounce those as new. The extension here uses **exact separated lattice times** \(t=0\) and \(t=N/3\), with the actual original massless Pfaffian, no gauge spectator, no valence mass or test smearing in time. It retains the precisely specified contact subtraction of that main fine-source algebra. No separated individual four fields, continuum finite normalized limit, or score change is claimed.

Let \(a=1/N\), and take two smooth real nonnegative nonzero spatial masks \(f,g\) with their natural fixed physical arguments. Regard the two lattice weights as
\[
 F_N(x,t)=a^{-1} f(ax)\,{\bf1}_{t=0},\qquad
 G_N(x,t)=a^{-1} g(ax)\,{\bf1}_{t=N/3}.
\]
The \(a^{-1}\) is the exact surface-weight normalization for the orthonormal zero-mode measure \(a^4\sum\); it does not change signs. This concerns the main donor scalar strength, not a proposed multiplicative continuum renormalization.

## Smooth kernel traces at the literal clocks

Fix a smooth admitted charge-one connection with a gap in the unprotected chirality, as in the main thermal_charge_one witness or the separate local cutoff-BPST construction. On the lattice zero-mode bundles use the actual overlap sign/operator, and the partition-of-unity compactness/rescaled spectral consistency on a fixed smooth connection. At each sufficiently fine native cutoff, its kernel consists of four pure-chiral smooth-limit modes. Every normalized sequence of lattice kernel spinors has a subsequence converging strongly in local \(L^2\) and weakly through the covariant derivatives to a norm-one continuum Dirac zero mode. In particular the lattice derivative in each local temporal chart is uniformly \(L^2\) bounded; this is the same free full-Brillouin-zone estimate, not an independent appeal to spectral convergence.

For a local cutoff supported inside one temporal/spatial coordinate box, make the interpolation piecewise linear in time and piecewise constant in space. The difference from the piecewise-constant four-dimensional interpolation is \(O(a)\) in \(L^2\), and its time derivative is bounded in \(L^2\) by the discrete derivative estimate. The exact piecewise-linear value at the specified sample time is the spatial interpolation of the actual lattice row, including local framing across the AP seam. On a fixed interval I of the local trivialization the Hilbert-valued trace inequality
\[
 \sup_{t\in I}\|w(t)\|_{L^2_x}^2
 \le |I|^{-1}\|w\|_{L^2(I;L^2_x)}^2
     +2\|w\|_{L^2(I;L^2_x)}\|w'\|_{L^2(I;L^2_x)}
\]
follows by integrating the derivative of \(\|w\|^2\) from a time with value at most the interval average. Apply it to the difference from the smooth continuum limit. Thus convergence is strong in \(L^2_x\) on the two exact time slices after using finitely many spatial patches, including at t=0 in a local spin gauge. The bilinear is unchanged by the sign of the AP local frame.

A nonzero smooth Dirac zero mode cannot have zero full-spinor trace on a relatively open part of a smooth spatial slice. If it did, in a chart crossing the slice extend the mode from one side by zero to the other. The distributional Dirac boundary term is Clifford multiplication by the normal times the zero trace, hence vanishes. Elliptic regularity makes the extended solution smooth and weak unique continuation applies first in that chart, then on the connected torus. This uses the standard [weak unique continuation for Dirac-type operators](https://arxiv.org/abs/math-ph/9910023), not an assumption of analytic gauge fields. Thus restricting the chosen chirality kernel to either one of the positive mask sets is injective. By finite dimension its normalized continuum norm has a strictly positive minimum, and the lattice trace compactness just proved transfers the lower bound (up to a fixed factor) to **each** compressed mask on the four-mode lattice kernel. A violating normalized kernel sequence would converge to a nonzero zero-trace continuum mode.

## Full original gauge integral and its scope

On every invertible massless history the original chiral covariance restricted to one Weyl block is the universal identity contact since \(D^{-1}-I\) anticommutes with chirality. With the exact main contact subtraction all invertible contributions vanish in the disjoint mixed coefficient. More explicitly, at zero source strength the scalar trace of the uncentered chiral insertion is \(b_F=\frac12\operatorname{Tr}(F_N P_+)\), and the mixed logarithmic derivative is \(-\tfrac12\operatorname{Tr}(F_NG_NP_+)=0\). For disjoint supports the local contact convention exactly yields the product of the subtracted bilinears. On singular histories the constant and linear coefficients vanish because the untwisted main index theorem and quaternionic chirality give nullity at least four. At degree four only a minimal kernel of the selected chirality contributes. On it the Pfaffian exterior expansion saturates all four kernel coordinates, and the complementary oriented factor \(p_{\rm red}\) is positive (the coefficient of \(m^2\) in the native massive vacuum Pfaffian on that sector). With \(\tau=\tfrac12\operatorname{Tr}_{\mathbb C}\) on the kernel and \(H_F,H_G\) the two compressed masks, the actual coefficient is
\[
 Z_{\rm slice}
 =Z_0^{-1}\int_{\text{selected pure four-mode sector}}
 p_{\rm red}\left[(\tau H_F)(\tau H_G)-\tau(H_FH_G)\right]\,d\mu_\beta .
\]
This is just the main exact identity with the specified single-slice masks. The bracket is nonnegative for arbitrary positive masks (the eigenvalues of \(\tau H_F I-H_F\) are the two quaternionic eigenvalues of \(H_F\) exchanged). At the smooth seed both compressed masks are uniformly positive by the exact-slice trace argument. Index, minimal nullity, strict positive smooth collar and the coefficient sign persist in an actual Haar-open neighborhood at each such N. Thus \(Z_{\rm slice}>0\) under the **entire original unscreened** gauge integral for all sufficiently fine compatible cutoffs, for any finite admissible beta where the bare Wilson factor is positive. The original unmarked microscopic massless Pfaffian is zero on the neighborhood; its nonzero contribution here comes from four-slot saturation, not vacuum probability or a replacement gauge law. Finite-N strict positivity alone makes no cutoff-uniform lower bound in \(Z_0\) units.

## Bulk pressure extension on the same established main coupling

On the specific main sequence \(N=32\cdot3^j,\ \beta=3\log N/\pi^2\) (j≥1), the pressure argument of [the main separated chiral law, eq. (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/chiral_bilinear_separation_law.md) extends without losing its logarithmic order:
\[
 |\log Z_{\rm slice}|\le C_{f,g} N^4\beta^{-1/40}.
\]
Take the same fixed smooth seed, clipped Pfaffian and relative vacuum pressure comparators as that proof. The only replacements are:
- The upper mixed-trace bound is now \(2N^2\|f\|_\infty\|g\|_\infty\), with only additive \(O(\log N)\) in the pressure. The actual \(p_{\rm red}\le N^2p_{1/N}\) comparison is unchanged.
- At the same seed, replace volume-mask injectivity by the literal-slice trace proof above, preserving a lower factor independent of N relative to \(p_{\rm red}\).
- The holomorphic exterior expansion is still bounded by at most \(C N^8\) total absolute mask weight on the original zero/two/four deleted Pfaffian minors. Indeed there are \(N^3\) sites per slice and each product of mask strengths is at most \(N^2\|f\|_\infty\|g\|_\infty\), with fixed spin/color and contact factor count. Thus, after dividing by the seed lower value, the same original minor compression bound and \(C\log V+CVd\) log-modulus estimate hold. Nonnegativity on the real ray is still exactly the mixed-trace identity. The same radial Blaschke–Harnack estimate, true collar/log boxes and gauge Jacobian from the main proof apply without changing their domains or costs.

This is the same subextensive *bulk log-pressure* estimate, not a uniform finite prefactor or continuum normalization. The next paragraph independently checks the pressure inputs for the other logarithmic coefficients on this same sequence; finite-N positivity itself does not require these inputs.

An independent audit verified the exact-time trace interpolation with the AP frame, hypersurface extension/unique continuation, the (a^{-1}) slice normalization, and the retained (O(N^8)) holomorphic absolute envelope on precisely the already calibrated pressure sequence.

## Verified logarithmic-coupling extension and whole-slice shape

On the same \(N=32\cdot3^j\), the pressure statement also holds at \(\beta=4\log N\), and uniformly for \(\beta/\log N\) in a compact positive interval. The already established [charge-four relative pressure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/charge_four_relative_pressure.md) supplies the seed and translated radial comparison uniformly there. For the upper, the independently checked [massless and massive relative pressure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/massless_relative_pressure.md) proof uses only the largest ternary cell \(L\le\beta^{1/3}\) dividing N eventually, the shell \(\beta E\le A_0V\), clipping \(\eta=\beta^{-1/30}\), the additive massive log cost \(3Vm^2/\eta^2\) at \(m=1/N\), and the arbitrarily strong fixed exponential pure gauge tail. The radial gauge boxes likewise use \(\beta\) and \(L\ll N\). No calibrated Ward mass, Ward determinant, or running selection enters this change of the positive logarithmic coefficient. There is no claim here for arbitrary size sequences that do not satisfy the cited cell comparison.

For the whole spatial slices \(f=g=1\), normalize instead by the exact nonzero homogeneous two-bilinear coefficient \(Z(1,1)\) of the main nonnegative two-site law. Calling its two time coordinates \(T_1,T_2\), the auxiliary ratio is exactly
\[
 \frac{Z_{\rm slice}}{Z(1,1)}
 =N^2\Pr(T_1=0,T_2=N/3)
 =N\Pr(T_2-T_1=N/3)\le N .
\]
The equality uses joint time-translation invariance of the original gauge average (for the even bilinears the AP sign cancels); the uniform marginal also gives the upper bound directly. For bounded masks replace the upper bound by \(N\|f\|_\infty\|g\|_\infty\). This shape normalization is not the original vacuum normalization and no positive limit is inferred for either ratio.
