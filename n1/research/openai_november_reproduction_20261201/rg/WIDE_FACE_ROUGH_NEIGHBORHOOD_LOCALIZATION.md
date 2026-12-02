# Low singular modes on the wide face must charge locally rough plaquettes

Rescale so the Wilson parameter is one and write \(D=W-x+K\), \(0<x<1\), for the original Wilson operator with adjoint covariant unitary shifts \(T_\mu\) and original thermal seam. Let
\[
 H_\mu=1-(T_\mu+T_\mu^\dagger)/2=B_\mu^\dagger B_\mu,\quad
 B_\mu=(1-T_\mu)/\sqrt2,\quad
 S_\mu=(T_\mu-T_\mu^\dagger)/2,\quad W=\sum_\mu H_\mu,\quad K=\sum_\mu\gamma_\mu S_\mu .
\]
The Euclidean \(\gamma_\mu\) are Hermitian. Hence \(K^\dagger=-K\), and since \(H_\mu^2-S_\mu^2=2H_\mu\), the exact identity is
\[
 D^\dagger D=x^2+2(1-x)W+\sum_{\mu<\nu}\{H_\mu,H_\nu\}
       +[W,K]-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu].
\]
For instance \(\{H_\mu,H_\nu\}=2B_\mu^\dagger H_\nu B_\mu+B_\mu^\dagger[B_\mu,H_\nu]+[H_\nu,B_\mu^\dagger]B_\mu\), where the last two terms are adjoints. Keep the first positive term and collect errors. Each error is a finite sum of shifts of commutators of two cross-direction covariant shifts or their inverses, multiplied by uniformly bounded fixed-stencil coefficients. A two-step cross-direction commutator equals the difference of two paths around one elementary plaquette: transport a factor \((\operatorname{Ad}U_p-I)\) to one endpoint. This holds also along the AP seam because the seam signs are a flat scalar connection. In the quadratic form a single such difference is bounded by a fixed multiple of \(\|\operatorname{Ad}U_p-I\|\) times the sum of site squared norms within bounded distance of that plaquette, by Cauchy–Schwarz on the finitely many endpoints. The incidence multiplicity is uniform.

Let \(\Omega_\epsilon\) be the fixed-radius union of sites near plaquettes with \(\|\operatorname{Ad}U_p-I\|>\epsilon\). Then, with constants independent of \(N\),
\[
 D^\dagger D\succeq (x^2-C\epsilon)I+2(1-x)W-C'P_{\Omega_\epsilon}.
\]
Thus at the auxiliary wide face \(x=1/2\), take \(\epsilon\) and the singular value threshold sufficiently small. Every normalized right singular vector below that threshold has order-one squared mass in \(\Omega_\epsilon\), even if the total gauge action is small. This complements the [localized low-action pocket](WIDE_NEGATIVE_LOW_ACTION_SOFT_POCKETS.md): average-action trimming fails because it does not bound how a fermion vector concentrates near defects. The result is fieldwise localization in the union of rough neighborhoods, not a probability bound for that union, a determinant density estimate, or a comparison of the integrated signed Ward endpoint. Such a comparison still needs localized probability and source-cofactor information on its original physical scale.

Let \(G=\Omega_\epsilon^c\), \(H=D^\dagger D\), and \(g=x^2-C\epsilon>0\). Then \(H_{GG}\succeq gI\); min--max bounds the number of singular values below \(\sqrt{g/2}\) by \(\dim(P_{\Omega_\epsilon})\). A right eigenvector of \(H\) of eigenvalue \(\lambda\le g/2\) satisfies \(v_G=-(H_{GG}-\lambda)^{-1}H_{G\Omega}v_\Omega\). Conjugating the bounded finite-range compression by an exponential distance weight of sufficiently small fixed exponent costs \(<g/4\) in operator norm. The weighted inverse bound and the boundary support of \(H_{G\Omega}\) give \(\|1_{\operatorname{dist}(\cdot,\Omega)\ge r}v\|_2\le C e^{-ar}\|v_\Omega\|_2\). If the rough set is empty there are no such modes.

This cannot be used to eliminate \(D_{GG}\) in an oriented Pfaffian: \(H_{GG}=D_{GG}^\dagger D_{GG}+D_{\Omega G}^\dagger D_{\Omega G}\). In fact the naive open \(D_{GG}\) can generate boundary modes even with flat interior. On the flat half-space with zero tangential momentum, its normal spin channel (choose \(\gamma_n=-1\) in the forward shift convention) is \((1-x)I-T_{\rm forward}\), with exact square-summable profile \((1-x)^n\). A long slab leaves an exponentially small far-boundary residue, and the smallest AP temporal momentum adds \(O(N^{-1})\). Thus signed elimination would need a boundary-retaining or augmented connector, not the gap of \(H_{GG}\) alone.
