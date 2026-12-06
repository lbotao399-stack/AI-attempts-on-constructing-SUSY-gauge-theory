# C15: full hard-collar thermal comparison of the intrinsic particle–hole variance

Take the literal positive massless, full-mixed terminal Pfaffian on the entire admitted hard collar, fixed transported width and AP time as before. Assume the established uniform gapped Hermitian Wilson-sign kernel and uniform accretivity \(\Re A_U\ge gI\) of the actual terminal \(A_U=D_U+\tau P_U\) on this collar. No variable patches or pinned exterior; the law is precisely the all-good law used for the matched Haar exponents (20:12). Let \(Q_U\) denote the literal finite-path transported block map, \(P_U=Q_U^\dagger Q_U\). Use the established exact particle–hole determinantal projection \(\mathcal K_U\), in block coordinates. In particular for \(x\ne y\) its block is a fixed spin/chirality factor times \(a(Q_U A_U^{-1}Q_U^\dagger)_{xy}\); all onsite identity terms are irrelevant to the intrinsic quadratic form. Let \(\mathcal I_U(f)\) be the exact intrinsic variance for a real test f, in the native trace normalization:
\[
 \mathcal I_U(f)=c_{\rm tr}\sum_{x,y}(f_x-f_y)^2
                 \|(\mathcal K_U)_{xy}\|_{\rm HS}^2 .
\]
Depending on conventions \(c_{\rm tr}\) absorbs the factor for signed count and quaternion versus complex trace; identical on both sides. The result is
\[
 \left|\mathbb E_{\rm all-good}\mathcal I_U(f)-\mathcal I_0(f)\right|
 \le C\big(\beta^{-1}+e^{-cN}\big)
       \sum_{\langle x,y\rangle_{\rm block}} |f_x-f_y|^2
 \qquad(\beta=4\log N).
\]
All constants may depend on the fixed transported block width, Wilson gap and terminal gap. The total gauge mixture variance is not bounded by this argument.

**Exact endpoint expansion in any chosen link frame.** Write \(L_\ell=\operatorname{Ad}U_\ell\in SO(3)\), \(\delta_\ell=\|L_\ell-I\|_{\rm F}\). Relative to identity the native finite-hop Wilson kernel \(H_U-H_0=\Delta H\) is exactly a sum of single-link finite-range terms linear in \(L_\ell-I\) or \(L_\ell^T-I\). For imaginary-axis resolvents the exact two-endpoint expansion is
\[
 R_U-R_0=-R_0\Delta H R_0+R_0\Delta H R_U\Delta H R_0.
\]
Both endpoint resolvents have weighted Combes–Thomas upper bound \(C(g_W^2+y^2)^{-1/2}\) at weight exponent fixed independent of \(N,U\). The sign integral is absolutely convergent on the difference terms. It follows that the kernel \(D_U-D_0\) is a sum of a literal linear-in-link-deviations kernel (free spin matrices times one color matrix \(L_\ell-I\) or its transpose) and a two-link remainder of size at \(x,y\) at most
\[
 C\sum_{i,j}e^{-a[d(x,i)+d(i,j)+d(j,y)]}\delta_i\delta_j.
\]
The exact first-order difference itself has a single-anchored sum \(C\sum_i e^{-a[d(x,i)+d(i,y)]}\delta_i\), from the ordinary endpoint resolvent identity. These bounds use no interpolation of gauge fields. Products of kernels preserve the respective finite chains after reducing a fixed decay exponent, by polynomial volume/Schur summation.

The full transported map \(Q_U\) is a sum of fixed-width paths. Expand products of \(L_\ell\) and their inverses along those paths by exact telescoping about identity, putting the terms with exactly one deviation in the linear part and expressing the remainder with two distinguished deviations and intervening products of uniformly bounded transport. There are boundedly many factors and all within fixed block distance, so the same chain bounds hold for \(Q_U-Q_0\) and \(P_U-P_0\), with fixed weakened exponents. Now use the exact second endpoint identity for \(A_U^{-1}\) as above, replacing its one-deviation part by the linear component of \(D_U-D_0+\tau(P_U-P_0)\), and retain all two-deviation terms. Uniform inverse exponential bounds follow from exponential locality and the endpoint terminal gap. Multiplying by \(Q_U,Q_U^\dagger\) and their first-order/two-deviation expansions yields the same structural decomposition of \((\mathcal K_U-\mathcal K_0)_{xy}\). In the exactly linear part the coefficients of each color deviation are color-scalar outside its sole matrix insertion, because every identity reference kernel and path is color-scalar.

**Color-traced pair bound.** The difference of squared HS norms has a linear cross term with \(\mathcal K_0\), plus a two-deviation remainder from the above expansion and the square of the exactly single-anchored endpoint difference. The color trace of an isolated adjoint deviation is exactly quadratic:
\[
 \operatorname{Tr}(L_\ell-I)
       =-\tfrac12\|L_\ell-I\|_{\rm F}^2
       =\operatorname{Tr}(L_\ell^T-I).
\]
Hence the linear cross term already has \(\delta_\ell^2\) rather than \(\delta_\ell\). For the remainder use \(\delta_i\delta_j\le(\delta_i^2+\delta_j^2)/2\). Each path length in the exponential bounds both \(d(x,y)\) and distance from x to either deviation; split exponents into fixed pieces, extract a pair factor and a selected anchor factor, and sum remaining exponential weights in the unused index. Thus for each chosen frame, all \(U\) in the collar,
\[
 \left|\|(\mathcal K_U)_{xy}\|_{\rm HS}^2
       -\|(\mathcal K_0)_{xy}\|_{\rm HS}^2\right|
 \le Ce^{-c d(x,y)}\sum_\ell e^{-c d(x,\ell)}\delta_\ell^2.
\]
Changing the fine link frame only conjugates the true block kernel by orthogonal color maps at the two block anchors, so the left side is unchanged. The free comparator is always chosen in identity coordinates and has its color-scalar form.

**Convert local link deviations to actual gauge action.** For each x choose a cube about its fine root of radius \(c_0N\) with no wrap. In this cube gauge-transform by the native transport along root-to-site lexicographic coordinate paths. For a link \(\ell\) staying well inside this cube, the transformed link is the holonomy of the loop comparing its two root paths and the link. Commute the elementary steps of the coordinate paths, cancelling immediate inverse steps. This writes the holonomy as a product of conjugates of fundamental plaquettes in a ball of radius \(C[1+d(x,\ell)]\), with at most \(C[1+d(x,\ell)]^2\) factors (even the smaller linear bound for this choice is unnecessary). For unitary transports \(\|I-\prod_jV_j\|\le\sum_j\|I-V_j\|\); by Schwarz and \(\|I-U_p\|_{\rm op}^2=2e_p\) for fundamental SU(2), the squared adjoint deviation is bounded by a polynomial in \(1+d(x,\ell)\) times the sum of \(e_p\) over that ball. Adjoint and fundamental deviation obey a fixed Lipschitz comparison. Outside the local cube use arbitrary frame extension and the uniform bound on all links, giving \(O(e^{-cN})\) in the weighted sum after absorbing the polynomial torus size. A plaquette included at radius r has \(d(x,p)\le C(1+r)\). Summing the polynomial times \(e^{-cr}\) over such links yields \(C e^{-c'd(x,p)}\). Consequently the frame-invariant pair difference is bounded by
\[
 Ce^{-c d(x,y)}\left[\sum_p e^{-c d(x,p)}e_p(U)+e^{-cN}\right].
\]
This is local gauge fixing for one observable at a time; it changes neither the integrated law nor the true projection. Nontrivial torus holonomy cannot be gauged away globally and is covered only by the local far-tail bound. The antiperiodic time sign is part of the free/actual Wilson hopping in both frames and not of the gauge plaquette.

**Take the true expectation.** The matched Haar exponent argument at 20:12 gives \(\mathbb E_{\rm all-good}e_p\le C/\beta\) at fixed width and \(\beta=4\log N\), including each finitely many block-translation orbit of plaquettes. Uniform summability of the exponential weights now gives the pair estimate times \(C(\beta^{-1}+e^{-cN})\). Finally \(\sum_{x,y}e^{-cd(x,y)}(f_x-f_y)^2\) is bounded by a constant times the displayed nearest-neighbor Dirichlet form: use the coordinate shortest path for each displacement, Schwarz over that path, and sum over all base vertices and displacements; the path-length squared is exponentially summable. This proves a free-reference thermal estimate for the entire hard-collar intrinsic component, without sparse assumptions and without a claim of a *relative* variance estimate if the free nearest-neighbor margin has not been separately checked. No control of the gauge conditional expectation covariance on the unrestricted collar, hard-collar prevalence in the full law, or rubric credit follows.
At b=1 with \(\tau>0\), the free reference also controls the nearest-neighbor Dirichlet form from below: \(A_0(p)=(\tau+a(p))I+i\gamma\cdot b(p)\), \(b_\mu(p)=\sin p_\mu/(2\rho(p))\). The \(\gamma_\mu\) component of \(A_0^{-1}(e_\mu)\) has the positive AP lattice mean of \(\sin^2 p_\mu/[2\rho((\tau+a)^2+|b|^2)]\), up to the Fourier orientation sign. This mean is bounded away from zero by the free uniform bounded symbols and the AP/spatial lattice sine square average. The unitary chirality factor and fixed nonzero scalar in the offdiagonal particle–hole block retain that norm. Thus at width one the additive thermal estimate also yields \(O(\beta^{-1}+e^{-cN})\) relative to the free intrinsic form; no such lower margin is assumed here at other widths.