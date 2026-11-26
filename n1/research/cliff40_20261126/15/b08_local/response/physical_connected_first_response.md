# Complete physical first-response Grams for the original Ward determinant

**Author:** ChatGPT, GPT-6 Astra Pro, `/root/b08_determinant_signal`; human operator Li Botao.  
**Task:** Issue149 / `cliff40-15`, original Wilson B08, under Issue104.  
**Input:** PR166 commit `e73b5f462ca661f3fee0d7b365915e79d7c921d9`; observed main `d752d60d42443378ada25f04e6d5d80e5b13b9bc`.  
**Date:** 27 November 2026. **Scope:** an exact finite-regulator response inequality; B08 and Wilson score40 are unchanged.

The estimate below controls the first derivative of the **original** determinant and determinant defect after the complete physical integration. Its right side contains positive, connected first-mark Grams. The complete marked source kernels are differentiated, as are every intervening transfer factor and the common normalization. No bound on a physical spectral gap, no decay of physical correlations, and no infinite-volume assertion is assumed or proved.

The compact SU(2) Wilson action, one adjoint Majorana field, all four spinor positions, all three colors, periodic gauge links and antiperiodic temporal gluino are retained. Work at finite N, \(\beta>0\), \(|m|\le1/2592\), and \(5\le t\le N-5\). The original prescribed \(t=N/3\) is covered when \(3\mid N\), \(N\ge15\). The differentiability argument holds on the larger open domain \(m>-1\). The distinction between fixed bare coupling RC and fixed output coupling RC′ is retained in Section6.

## 1. Canonical source normalization cancels before differentiation

Use the complete local coherent map of [the pinned source theorem](sources/source_transfer_theorem.md), and the canonical density of [the pinned mass-response theorem](sources/thermal_state_mass_response.md):

\[
\begin{aligned}
B_m&=(1+m)I+W_s,\qquad 0\le W_s\le6I,\\
F_m^{\mathrm{can}}
&=e^{-c^TA_{\mathrm{can}}c/2}\,
\det B_m\,\Gamma(B_m^{-1})\,
e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2}.
\end{aligned}                                                    \tag{1}
\]

There are \(6N^3\) canonical complex modes per slice. The operator \(\Gamma\) contains every occupation degree, and \(A_{\mathrm{can}}\) is independent of (m). With the original \(2\kappa=1/(m+4)\), the hopping convention satisfies exactly

\[
B_\kappa=(2\kappa)B_m,\qquad
A_\kappa=(2\kappa)A_{\mathrm{can}},\qquad
F_\kappa=(2\kappa)^{6N^3}F_m^{\mathrm{can}}.                 \tag{2}
\]

Each original canonical gluino is \(\sqrt{2\kappa}\) times its hopping variable. The complete ordered source map, for a monomial of degree (r+s), has the factor \((2\kappa)^{-(r+s)/2}\). These two factors cancel for every complete monomial, including every coincident contact:

\[
F_\kappa[\psi_{i_1}^{\mathrm{can}}\cdots\psi_{i_r}^{\mathrm{can}}
\bar\psi_{j_1}^{\mathrm{can}}\cdots\bar\psi_{j_s}^{\mathrm{can}}]
=(2\kappa)^{6N^3}
c_{i_1}\cdots c_{i_r}F_m^{\mathrm{can}}
c_{j_1}^\dagger\cdots c_{j_s}^\dagger.                         \tag{3}
\]

The exact Grassmann permutation sign is retained when placing a monomial in this order. In particular, (3) does not replace the image of a product by the product of separately mapped fields. The remaining factor in (3) cancels the original oriented Berezin Jacobian on that slice. Hence this is a cancellation of the complete polynomial, not a choice of source degree.

We can therefore use the published spatially centered transfer with its canonical density directly:

\[
M_g=(vF_m^{\mathrm{can}})^{1/2},\qquad
T=M_g K M_g,\qquad Z_N=\operatorname{Tr}_{\mathrm{physical}}T^N.
                                                                  \tag{4}
\]

Here (v) is the unchanged spatial Wilson weight and (K) the unchanged gauge convolution. Equation (4) is exactly the earlier \((2\kappa)^{-6N^3}M_g^{\mathrm{hop}}K M_g^{\mathrm{hop}}\), since \(M_g^{\mathrm{hop}}=(2\kappa)^{3N^3}M_g\). Every four-step source mark has the same cancellation, including its two boundary half densities and three interior densities. There is consequently no residual hopping-to-canonical scalar source derivative to estimate.

## 2. Complete marked kernels are differentiable on the actual finite-regulator domain

Use the complete four-step kernels \(T_\Phi^{(4)}\) of [the physical strip theorem](sources/full_ward_defect_adjoint.md). The sources needed here are \(\chi\), \(\partial_0^cS_0\), \(\partial_0^cT_0\), and the complete \(B_0\). Their complete ordered source polynomial is inserted before every interior coherent integration. All cubic and coincident terms remain. The centered differences are exactly

\[
\begin{aligned}
T_\chi^{(4)}&=T T_\chi^{(2)}T,\\
T_{\partial_0^cS_0}^{(4)}
&=\frac12\bigl(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2\bigr),\\
T_{\partial_0^cT_0}^{(4)}
&=\frac12\bigl(T^2T_{T_0}^{(2)}-T_{T_0}^{(2)}T^2\bigr).
\end{aligned}                                                    \tag{5}
\]

All parameter derivatives below act on these entire expressions. In particular the superscript (c) is the original centered difference and is never replaced by a continuum derivative.

For clarity about operator domains, fix any compact parameter rectangle inside \(\beta>0,m>-1\). The finite Fock matrix \(vF_m^{\mathrm{can}}(U)\) is smooth in the parameters and continuous in the compact spatial links. It has a positive lower bound there. More explicitly, at any fixed (m>-1),

\[
\inf_U\lambda_{\min}(vF_m^{\mathrm{can}})
\ge \inf_U v(U)\,
\exp\!\left[-2\sup_U\left\|\frac12c^TA_{\mathrm{can}}c\right\|\right]
\min\{1,1+m\}^{6N^3}>0.                                         \tag{6}
\]

This is a one-slice finite-matrix statement. It is not a lower bound on nonzero physical excitation energies. The derivative of the full multiplication square root is given, without a physical inverse transfer, by the convergent integral

\[
\partial M_g
=\int_0^\infty e^{-uM_g}\,\partial(vF_m^{\mathrm{can}})\,
e^{-uM_g}\,du,
\qquad
\|\partial M_g\|
\le\frac{\|\partial(vF_m^{\mathrm{can}})\|}
{2\sqrt{\inf_U\lambda_{\min}(vF_m^{\mathrm{can}})}}.             \tag{7}
\]

The notation \(\partial\) denotes either bare parameter derivative or the derivative along a specified real differentiable parameter curve. The bound in (7) is finite on each such compact rectangle; it is used for existence, and is not inserted as a uniform ultraviolet estimate.

The half kinetic kernel also has its actual first coupling derivative. For one SU(2) link, its convolution eigenvalue on the representation of dimension (l+1) is

\[
\lambda_l(\beta)
=\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta}
=e^{-\beta}\left(\frac\beta2\right)^l
\sum_{k=0}^\infty\frac{(\beta^2/4)^k}{k!(l+1+k)!}.              \tag{8}
\]

Indeed its normalized character integral is \(\frac{2e^{-\beta}}{\pi(l+1)}\int_0^\pi e^{\beta\cos u}\sin u\sin((l+1)u)\,du\). Integration by parts gives the first expression in (8), and expanding the exponential gives the displayed positive series. These are eigenvalues of the original Wilson one-link kernel; no physical transfer energies enter. If \(0<\beta_-\le\beta\le\beta_+\), then termwise differentiation of this positive series gives

\[
\begin{aligned}
0<\lambda_l(\beta)
&\le\frac{(\beta_+/2)^l}{(l+1)!}e^{\beta_+^2/4},\\
|\partial_\beta\log\lambda_l|
&\le 1+\frac l{\beta_-}+\frac{\beta_+}{2(l+2)}.
\end{aligned}                                                    \tag{9}
\]

For the last term, multiplying the (k)-th summand by (k) gives the ((k-1))-th summand times \((\beta^2/4)/(l+1+k)\), at most \((\beta^2/4)/(l+2)\). Thus the mean of (2k/\beta) is at most \(\beta/[2(l+2)]\). Here \(\chi_l\) denotes the full SU(2) character of the representation of dimension \(l+1\). The bound \(|\chi_l(U)|\le l+1\) now bounds the kernel and derivative of (K^{1/2}) by the convergent series

\[
\sum_{l=0}^\infty(l+1)^2
\left[1+\frac12\left(1+\frac l{\beta_-}
 +\frac{\beta_+}{2(l+2)}\right)\right]
\left[\frac{(\beta_+/2)^l}{(l+1)!}e^{\beta_+^2/4}\right]^{1/2}
<\infty.                                                        \tag{10}
\]

All spatial kinetic links are retained; their finite product and first derivative therefore have bounded continuous kernels and finite Hilbert–Schmidt norms. No bound on \(K^{-1}\partial_\beta K\) is assumed: its one-link eigenvalue ratios need not be bounded.

The complete source coefficients have bounded gauge dependence on compact links. Formula (3), (7), bounded differentiated Wilson kernels and finite interior Haar integration show that every \(T_\Phi^{(4)}\) is continuously differentiable in operator norm on this domain. For \(B_0\), its explicit \(\beta^{-1}\) cubic coefficient is differentiated as well. The original bare \(\chi,S_0,T_0\) have no explicit bare parameter derivative; their complete represented kernels nevertheless have the derivatives just described.

## 3. Integer thermal products and the full real first-mark Gram

The physical Hilbert space and its inner product are fixed as parameters vary. Every factor below preserves that original gauge-invariant space. To avoid differentiating fractional powers of the physical transfer, define its full integer-product factors by

\[
T^{[2k]}=T^k,\qquad
T^{[2k+1]}=T^kM_gK^{1/2},\qquad k\ge0.
\tag{11}
\]

This notation only specifies a factor of the complete operator:

\[
T^{[n]}(T^{[n]})^\dagger=T^n.
\tag{12}
\]

There is no inverse physical transfer and no selection of eigenstates. All derivatives consist of the complete ordered finite Duhamel sum

\[
\partial T^k=\sum_{j=0}^{k-1}T^j(\partial T)T^{k-1-j},
\qquad
\|\partial T^k\|_1
\le k\|T\|^{k-1}\|\partial T\|_1,\quad k\ge1,                 \tag{13}
\]

together with (7), the derivative of (K^{1/2}), and the complete source derivative. The transfer and its derivative are trace class since \(M_gK^{1/2}\) and its derivative are Hilbert–Schmidt. Equations (7), (10), (13), the finite product rule and the Schatten ideal inequalities prove existence of every Hilbert–Schmidt derivative used next. No separation of transfer eigenvalues is used in this argument.

Suppose \(c_2>0\). For a complete source \(\Phi\), the bracket below means the **entire spinor column of Hilbert–Schmidt matrices**, with a single common positive scalar normalization:

\[
[\Phi]_{t,\chi}
=\frac{(T^{[t-4]})^\dagger T_\Phi^{(4)}T^{[N-t-4]}}
{\sqrt{N^3Z_Nc_2}}.
\tag{14}
\]

The denominator squared is exactly the sum of the squared Hilbert–Schmidt norms of the unnormalized full \(\chi\) column. Thus (14) can be formed without separately estimating the partition. We write \(\partial[\Phi]_{t,\chi}\) for its full derivative, including both outer factors, the complete marked kernel and this common denominator. It does not mean the derivative of the bare field polynomial alone.

Use the underlying **real** Hilbert space with inner product

\[
\langle[\Phi],[\Psi]\rangle
=\operatorname{Re}\sum_\alpha
\operatorname{Tr}_{\mathrm{physical}}
([\Phi]_\alpha^\dagger[\Psi]_\alpha).
\tag{15}
\]

Every real and imaginary coordinate of every matrix entry remains. This convention is essential: normalization gives the real identity \(\langle[\chi],\partial[\chi]\rangle=0\); it does not assert vanishing of a complex inner product. All products below use (15), so no imaginary term of a complex norm is dropped. Subscripts \(t,\chi\) on bracketed columns are suppressed only within the following displayed calculations.

The actual readout signs, full odd order and complete four-step trace were proved in [the physical strip theorem](sources/full_ward_defect_adjoint.md). Since the original amplitudes are real, they imply exactly

\[
\begin{aligned}
\langle[\chi],[\chi]\rangle&=1,&
\langle[\chi],\gamma_0[\chi]\rangle&=\frac{c_1}{c_2},\\
\langle[\chi],[\Phi]\rangle
&=\frac{\ell_2(\mathcal G^{\Phi,\chi})}{c_2},&
\langle\gamma_0[\chi],[\Phi]\rangle
&=\frac{\ell_1(\mathcal G^{\Phi,\chi})}{c_2},\\
\langle[\Phi],[\Phi]\rangle
&=\frac{\ell_2(\mathcal G^{\Phi,\Phi})}{c_2}.&&
\end{aligned}                                                    \tag{16}
\]

The last line applies to the four sources in Section2, all of which have the same complete reflected adjoint as \(\chi\). For \(\partial_0^cT_0\), this follows from \(S_0=\gamma_0\chi-2T_0\): \(T_0\) has the opposite adjoint, and the exact centered commutator (5) reverses that sign.

## 4. An actual first-response inequality in complete Grams

The following nonnegative first-mark quantity is written as its full Gram expression. Tensor products in its derivation are tensor products of the real space (15); they retain two independent complete physical copies:

\[
\begin{aligned}
&\frac12\left\|\partial\bigl(
[\chi]\otimes[\Phi]-[\Phi]\otimes[\chi]\bigr)\right\|^2\\
&=\langle\partial[\chi],\partial[\chi]\rangle
       \langle[\Phi],[\Phi]\rangle
  +\langle\partial[\Phi],\partial[\Phi]\rangle\\
&\quad-\langle\partial[\chi],[\Phi]\rangle^2
       -\langle[\chi],\partial[\Phi]\rangle^2
       -2\langle\partial[\chi],\partial[\Phi]\rangle
          \langle[\chi],[\Phi]\rangle
\ \ge0.
\end{aligned}                                                    \tag{17}
\]

It is a Gram identity for all four full columns and their first marks. In particular the negative mixed terms in (17) are retained; bounding its individual factors first would lose the connected cancellation.

The corresponding value Gram minors are

\[
\begin{aligned}
\frac12\|[\chi]\otimes\gamma_0[\chi]
             -\gamma_0[\chi]\otimes[\chi]\|^2
&=\frac{c_2^2-c_1^2}{c_2^2},\\
\frac12\|[\chi]\otimes[\Phi]-[\Phi]\otimes[\chi]\|^2
&=\frac{c_2\ell_2(\mathcal G^{\Phi,\Phi})
               -\ell_2(\mathcal G^{\Phi,\chi})^2}{c_2^2}.
\end{aligned}                                                    \tag{18}
\]

Expanding their full two-copy pairing, with neither factor removed, gives

\[
\begin{aligned}
&\frac{c_1\ell_2(\mathcal G^{\Phi,\chi})
       -c_2\ell_1(\mathcal G^{\Phi,\chi})}{c_2^2}\\
&=-\frac12\left\langle
[\chi]\otimes\gamma_0[\chi]-\gamma_0[\chi]\otimes[\chi],
[\chi]\otimes[\Phi]-[\Phi]\otimes[\chi]
\right\rangle.
\end{aligned}                                                    \tag{19}
\]

Differentiate this equality, with the admitted derivatives from Section3, and apply Cauchy–Schwarz only afterwards. The result is the actual physical first-response estimate

\[
\boxed{\begin{aligned}
&\left|\partial
 \frac{c_1\ell_2(\mathcal G^{\Phi,\chi})
       -c_2\ell_1(\mathcal G^{\Phi,\chi})}{c_2^2}\right|\\
&\le
\left[\frac{c_2^2-c_1^2}{c_2^2}\right]^{1/2}
\left[\frac12\left\|\partial\bigl(
[\chi]\otimes[\Phi]-[\Phi]\otimes[\chi]\bigr)\right\|^2\right]^{1/2}\\
&\quad+
\left[\frac{c_2\ell_2(\mathcal G^{\Phi,\Phi})
               -\ell_2(\mathcal G^{\Phi,\chi})^2}{c_2^2}\right]^{1/2}
\left[\frac12\left\|\partial\bigl(
[\chi]\otimes\gamma_0[\chi]
 -\gamma_0[\chi]\otimes[\chi]\bigr)\right\|^2\right]^{1/2}.
\end{aligned}}                                                   \tag{20}
\]

Each differentiated factor on the right is precisely the complete positive Gram expression (17), with \(\Phi\) or \(\gamma_0\chi\) in its second slot. For the latter it is also exactly

\[
2\langle\partial[\chi],\partial[\chi]\rangle
-2\langle\partial[\chi],\gamma_0[\chi]\rangle^2
-2\frac{c_1}{c_2}
       \langle\partial[\chi],\gamma_0\partial[\chi]\rangle
\ge0.                                                           \tag{21}
\]

These are full Gram minors and first-mark Grams, not projected fields. A zero value minor is allowed. If (c_2=0), the positive original Gram forces (c_1=0) and both original mixed amplitudes to vanish; the determinant is then zero, and (20) makes no normalized claim. On the original nonzero-determinant domain, (c_2>0) follows automatically.

For the original determinant take \(\Phi=\partial_0^cT_0\). The left side of (20) becomes

\[
\left|\partial\frac{c_1\tau_2-c_2\tau_1}{c_2^2}\right|.
\tag{22}
\]

For the original defect take \(\Phi=\partial_0^cS_0\). The original mixed Ward equations give

\[
c_1s_2-c_2s_1=-(c_1b_2-c_2b_1),
\tag{23}
\]

so (20) controls \(\left|\partial[(c_1b_2-c_2b_1)/c_2^2]\right|\) with only the original \(\chi\), \(\partial_0^cS_0\) source marks in its right side. The full first response has not been inferred by differentiating the previous value inequality.

## 5. Exact connected cancellations before Cauchy–Schwarz

First, a common positive scalar change \(T\mapsto fT\), \(T_\Phi^{(4)}\mapsto f^4T_\Phi^{(4)}\) scales both integer-product factors in (14) by their full half-degree and the unnormalized column by \(f^{N/2}\). It scales its full squared norm by (f^N). Thus every column (14), every full derivative and every term in (17)–(20) is unchanged. The same cancellation applies to a common positive source rescaling. No extensive scalar normalization response remains in (20).

Second, for any differentiable **real** scalar \(\mu(\beta,m)\), direct expansion gives

\[
\begin{aligned}
&[\chi]\otimes([\Phi]+\mu[\chi])
-([\Phi]+\mu[\chi])\otimes[\chi]\\
&=[\chi]\otimes[\Phi]-[\Phi]\otimes[\chi].
\end{aligned}                                                    \tag{24}
\]

Differentiation retains the four terms involving \(\mu\partial[\chi]\) and \((\partial\mu)[\chi]\); they cancel exactly in this equality. Hence the full positive value minor (18), the complete first-mark Gram (17), and the left side of (20) are invariant. This identity does not replace the original source by another source or integrate out a direction. It verifies cancellation between the two independent full products that already define the original determinant.

For the actual defect this cancellation is supplied by the complete **physical** operator identity

\[
T_{B_0}^{(4)}
=-T_{\partial_0^cS_0}^{(4)}-mT_\chi^{(4)}.
\tag{25}
\]

The imported proof performs Ward integration in the unfixed compact strip between arbitrary physical Gauss-invariant boundary wavefunctions before identifying the transfer; it does not assume a raw gauge-fixed kernel identity for unphysical boundaries. Alternatively, applying the original Ward variation successively in the two disjoint source supports proves the fully integrated selfcorrelation identity directly. No spectator contact occurs at the stated separations. The full cubic \(B_0\) and its six-gluino self-source are retained before this complete integration.

Equations (24)–(25) therefore cancel the explicit bare-mass term and its first derivative in the actual response Gram. They do not cancel the implicit mass derivative of the full action, complete kernels or thermal propagation. These remaining first marks are exactly what (17) measures.

## 6. Original RC, RC′, and the missing quantitative supplier

For original RC use \(\partial=\partial_m\) at fixed bare \(\beta\). For RC′, wherever the already defined output coupling has \(\partial_\beta\beta_0\ne0\), the same proof applies to the full directional derivative

\[
\partial
=\left.\frac{d}{dm}\right|_{\beta_0=\bar\beta}
=\partial_m
-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta.
\tag{26}
\]

Every coupling mark in (7)–(14) is then retained. In particular a use of the complete (B_0) source would retain its explicit differentiated cubic coefficient. No property of \(\beta_0\), its inverse, or the trajectory domain is proved by (26).

The result is stronger than the previous extensive trace-norm estimate for a fixed bounded test: (20) applies to the **actual full parameter-dependent marked currents**, and its first-mark Grams preserve the connected normalization and affine source cancellations before any estimate. It is also distinct from the previous value-only determinant-defect Gram. Its existence proof is finite-regulator and keeps all kinetic character labels, thermal states, gauge links, source coefficients and independent integrations.

What remains is a quantitative bound on the complete first-mark Grams (17) at the original physical current signal scale, together with the original determinant margin, endpoint signs, physical Ward-mass slope and trajectory-domain bounds. Finite existence of (17) does not imply a cutoff-uniform small bound. The known complete conditional coarse-source estimates have not yet been shown to supply this fully integrated positive quantity. No exponential clustering, spectral mass gap, or infinite-volume limit is substituted for that missing local/renormalization estimate.

## 7. Exact verification and provenance

Run `python3 -I -B verify_physical_connected_first_response.py --check`. The verifier checks the complete coherent normalization cancellation with every two-mode source monomial and nonzero pairing; the real first-mark Gram including complex matrix coordinates and a negative control for the incorrect complex simplification; integer transfer factors and their exact ordered derivatives; the two-copy response inequality; parameter-dependent common scalar and affine-source cancellations; and all imported byte/hash pins. A finite full-spinor/color source fixture checks the marked trace formulas without omitting any of its states or source entries. Its \(B_0\) mark checks only the already integrated Ward-operator relation; the actual cubic source identity is supplied by the separately reviewed imported theorem. Such auxiliary finite fixtures are exact algebra checks, not a finite replacement for the physical Hilbert space or evidence of an ultraviolet-uniform bound. The all-mode physical differentiability statement is proved analytically above. Separate internal AI review is required; no Lean verification is claimed.
