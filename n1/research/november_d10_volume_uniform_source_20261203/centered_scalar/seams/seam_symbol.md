# Four-axis comparison for the physical scalar susceptibility

Independent local research for Renko6626, Issue #301, by OpenAI Codex. Wilson gauge action, one adjoint Wilson–Majorana fermion. The original spin structure \(o\) is periodic in space and antiperiodic in time. Write \(A\) for the all-antiperiodic comparison spin structure. Use the same Haar/Gauss normalization, oriented Pfaffian and coupling for both.

On the admitted running cubes \(3\mid N,\ \beta=4\log N\), fix \(0<b<77/100\) and \(-b/\beta\le m\le 1/2592\) inside the bare cap. Put \(x=1+m,\ \tau=\log x,\ V=N^4\). For a real four-dimensional profile \(f\), the Hessian \(H_\sigma[f,f]\) differentiates \(\log Z_\sigma\) with additive site displacements \(u f_z\) in \(\log(1+m_z)\). Let \(p_\sigma=V^{-1}\log Z_\sigma\) at a homogeneous log mass. For every \(M\), uniformly over this mass interval, there is a scalar \(\epsilon_N=O_{b,M}(N^{-M})\) for which
\[
  0\le H_o[f,f]\le (p_o''(\tau)+\epsilon_N)\sum_z f_z^2. \tag{1}
\]
Here and below derivatives are at fixed bare coupling. The zero-frequency eigenvalue of this full susceptibility is exactly \(p_o''\). Equation (1) supplies an upper bound for every spatial and temporal Fourier mode using the original pressure. The sharper physical estimate for the centered covariance still needs two powers of the lattice spacing even under a hypothetical order-one bound for \(p_o''\).

## Exact all-AP inequality

For any rectangular torus with periods \(N_\mu\), \(V=\prod_\mu N_\mu\), any stiffness and \(x>0\),
\[
   Z_A(\tau+u f)\ \le\ \prod_{z\in\Lambda} Z_A(\tau+u f_z)^{1/V} \tag{2}
\]
for real \(u\) near zero. On the right each partition has a homogeneous mass. Use any coordinate \(\mu\) as thermal time. Along each of its slices the arbitrary positive mass matrix \(X=\operatorname{diag}(x e^{u f_z})\) replaces the middle hole multiplier by the complementary exterior power of \((W_\perp+X)^{\mathsf T}\). The fixed shear, positive gauge convolution, spatial weight and Gauss projection give a positive operator \(T_j=L^*G_j L\) with the same \(L\) on each slice. The real spectator seam signs preserve the adjoint relation and \(W_\perp\ge0\). The normal AP seam yields the ordinary trace. Schatten Hölder gives
\[
   \left|\operatorname{Tr}\prod_{j=1}^{N_\mu}T_j\right|
   \le\prod_j(\operatorname{Tr}T_j^{N_\mu})^{1/N_\mu}.
\]
Each factor repeats its whole mass slice throughout direction \(\mu\) and retains the same four spin seams. Apply this successively along all coordinates, retaining previously repeated directions. The formula holds with the original coherent normalization, including any common mass-independent factor. At \(u=0\) both sides of (2) coincide and are positive. The scalar partition is real and positive in a neighborhood by continuity. Differentiating the logarithms twice proves \(H_A[f,f]\le p_A''(\tau)\sum_z f_z^2\). Translation invariance diagonalizes this real Hessian on the bosonic Fourier grid, independent of fermion spin seam. The all-AP symbol satisfies \(F_A(k)\le F_A(0)\). This proof requires neither a sign for an individual gauge-fiber Pfaffian nor entrywise positivity of spatial correlations.

[Native four-axis AP trace and seam signs, lines 1–14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md#L1-L14). [Canonical noncommuting local mass factor, original source and contacts, lines 69–124](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/08bc3c13cca38c738da264e87c6c21c447b149ab/n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md#L69-L124).

Applying the same Hölder inequality in only direction \(\mu\) gives the pointwise refinement \(F_A(k)\le F_A(k^{(\mu\to0)})\), with all other momentum coordinates unchanged. Indeed the Hessian of the once-repeated profile is computed on the original all-AP lattice. Apply the real bound to the real and imaginary parts of \(e^{ik\cdot z}\) and add. Repeating the mass slice at coordinate \(j\) produces the character \(e^{i\sum_{\nu\ne\mu}k_\nu z_\nu}\) times the constant phase \(e^{ik_\mu j}\), which cancels in its squared norm. The same one-coordinate inequality passes to \(o\) up to \(2\delta_N\) below.

## Transfer of the full Hessian through the three spatial seams

Let \(G\) be the common angular good event, with no marked open Neumann box at threshold \(u_0/\beta,\ u_0=77/100\). A unitary twist is removed by a scalar site frame on each open box, so \(G\) is common to all the spin choices. On \(G\), every real seam has the positive physical orientation and \(\operatorname{Re}D_m\ge (u_0-b)/\beta\). For each real seam the complementary absolute undivided vacuum, two- and four-Grassmann-row integrals, divided by that seam's own signed vacuum, are each bounded by \(C_b(1+\beta)^2 e^{-c_b\beta^2}\) for unit site rows. Indeed the positive auxiliary with the adaptive mass bonus satisfies the joint exceptional estimate \(\mathbb E_{\rm aux}[1_{G^c} e^{K u_0 v/\beta}]\le C_K e^{-c\beta^2}\). The physical undivided bordered cofactor costs \((C_b\beta)^j e^{C_bu_0 v/\beta}\) at degree \(2j\); the vacuum conversion is \(Z_{\rm aux}/Z_\sigma=1+O(e^{-c_b\beta^2})\). The bordered identity includes singular configurations and remains valid on each real spin seam: only internal open-box edge forms enter the mark, seam signs have unit norm, and charge conversion retains its orientation. This argument never integrates inverse powers of the physical Pfaffian on \(G^c\).

[All-degree exceptional cofactor and normalization, lines 5–19](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/all_period_clipped_normalization.md#L5-L19). [Common positive good-event density, real-seam exceptional estimate, lines 17–29](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md#L17-L29). [Threshold \(77/100\) and its domain](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md#L1-L9).

On \(G\), switching one real seam changes \(\log p(U)\) by at most \(C_b (V/N_\mu)\beta e^{-c_bN_\mu/\beta}\). In the one-direction annulus proof, spread the logarithmic twist over \(N_\mu\) parallel steps. The logarithmic determinant derivative in its imaginary twist angle is bounded by \(C V\beta/N_\mu\) on a strip of width \(c_b N_\mu/\beta\). Its mean Fourier coefficient is zero because the determinant on the unitary circle is real positive by accretivity and \(\gamma_5\)-Hermiticity. The nonzero coefficients decay exponentially in this width. At the two real seams take the oriented square root by positive-mass continuation. Integrating this relative vacuum comparison over \(G\) and adding the absolute exceptional bounds compares the two normalized good densities at the same quantitative order, including their signed vacuum denominators. This uses a multiplicative vacuum comparison on \(G\), stronger than an extensive seam free-energy bound.

[Wilson twist annulus and zero winding, lines 20–32](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_winding.md#L20-L32).

For fixed \(z,w\), including \(z=w\), put the seam to be changed at a gap whose endpoint slices are at least \(\lfloor N_\mu/4\rfloor-2\) from both coordinates. Moving a real seam rephases spinors; all closed scalar contractions below are invariant. On \(G\), \(S_\sigma=D_{m,\sigma}^{-1}\) has norm at most \(C_b\beta\). Conjugate \(D\) by the exponential of \(\alpha\) times periodic distance along the changed direction, \(\alpha=c_b/\beta\). The hopping perturbation is at most \(e^\alpha-1\), so the conjugated inverse has the same \(C_b\beta\) bound. Consequently its block between a marked site and the seam strip is at most \(C_b\beta e^{-\alpha(\lfloor N_\mu/4\rfloor-2)}\) in either direction. In the resolvent identity the changed hopping is bounded independently of size and supported on this seam strip at both ends. Thus the \(zz,ww,zw,wz\) blocks in a common seam frame differ by at most \(C_b\beta^2 e^{-c_b N_\mu/\beta}\).

At a good field the first coefficient is \(J_z=(x/2)\operatorname{tr} S_{zz}\). The mixed second coefficient, divided by the *same* Pfaffian, is
\[
 J_zJ_w-\frac{x^2}{2}\operatorname{tr}(S_{zw}S_{wz})
       +\mathbf1_{z=w}J_z .
\]
The trace is real in these scalar readings, or take its real part. The last term is the log-mass coordinate contact. This formula includes distinct spatial sites on the same time slice. The bad-event treatment uses only the complete undivided one- and two-insertion polynomials, and exactly one additional first-coefficient contact at \(z=w\). Comparison of first moments and subtraction of their products gives the connected Hessian, uniformly for every pair of fine sites. Each good coefficient is \(O_b((1+\beta)^2)\). Switching the three spatial seams in turn and summing the site error over a row proves
\[
  \|H_o-H_A\|_{\rm op}\le \delta_N,\qquad
  \delta_N=C_b(1+V)^3(1+\beta)^5
             \left(e^{-c_b N_{\min}/\beta}+e^{-c_b\beta^2}\right).
\]
The displayed polynomial is a convenient overestimate, with \(N_{\min}=\min_\mu N_\mu\). In particular \(|p_o''-p_A''|\le\delta_N\). Equation (1) follows with \(\epsilon_N=2\delta_N\); positivity of the original Hessian follows from its original positive time transfer and the local hole excess. No assumption on absolute spatial covariances or the sign of the pointwise temporal Pfaffian is needed.

For rectangular cutoff-first use, (2) holds on every shape. The signed comparison just proved works on admitted cubic \(N^4\); its box proof also works for fixed positive physical aspect ratios with \(\beta=4\log N,\ N_\mu\asymp N\). Each side partitions into open intervals of lengths \([L,2L]\) at \(L\asymp\sqrt\beta\); the local angular estimates are uniform on these rectangles. There are at most \(V\) choices of a single box. The exponential generating estimate over subsets costs \(O(V e^{-cL^4})\), absorbed in \(e^{-c'\beta^2}\). The scalar heat comparison on unequal sides has diagonal inverse bounded independently of \(N\): its per-site trace is bounded by the integral of \(e^{-c t/\beta}\prod_\mu (C/\sqrt{1+t}+C/N_\mu)\), which is bounded for fixed positive aspect ratios. The same bordered estimate and winding proof now use the particular \(N_\mu\) when turning a seam. In fact the volume count works for polynomial \(V\) and the stated superpolynomial vacuum error holds if \(N_{\min}/(\beta\log N)\to\infty\). This rectangle argument only supplies finite-cutoff comparisons. It does not identify a common mass and scale trajectory as the physical periods change.

[Open boxes and auxiliary comparison, lines 11–13 and 40–44](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/conditional_angular_forest.md#L40-L44). [Polynomial rectangular volume in the signed winding proof, lines 54–64](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_winding.md#L54-L64).

## Physical time, mass averaging and the remaining price

Use the real spatial source \(\phi_a(\mathbf y)=\phi(a\mathbf y)\) at every slice. With \(D_n(d)=\min(n,2d+1)\), \(n=N_0,\ 1\le d\le n/2\), the centered positive folded transfer covariance of the question obeys
\[
 \int e^{-ad E}\,d\nu_\phi(E)\ \le C_d(\phi)
 \ \le \frac{\|\phi_a\|_{\ell^2}^2}{D_n(d)}
       [p_o''(\tau)+\epsilon_N]. \tag{3}
\]
Indeed \(H_o[\phi_a,\phi_a]/n=\sum_{j=0}^{n-1} C_j(\phi)+E_{\rm hole}(\phi)\). The exact one-slice excess includes both \(U^*\mathrm d\Gamma((Q-D^2)^{\mathsf T})U\) and \(U^*M(I-UU^*)MU\); each is positive. After this subtraction \(C_j\) is the centered cyclic covariance even at \(j=0\). It is symmetric and nonincreasing up to the midpoint by the folded scalar spectral formula, so at least \(D_n(d)\) terms dominate \(C_d\). Combined with (1), this proves (3). For \(s>0\) inside half the physical period use \(d=\lfloor s/a\rfloor\) on sufficiently fine grids; the Laplace integral decreases with its argument.

Let \(I\) be any log-mass interval contained in the angular interval at this cutoff, with fixed bare \(\beta\). The original one-particle cap gives \(0\le p'_o\le6\). Integrating (3) yields the genuine homogeneous-mass average
\[
   \int_I C_d(\phi;\tau)\,d\tau
   \le \frac{\|\phi_a\|_{\ell^2}^2}{D_n(d)}
       [p'_o(\sup I)-p'_o(\inf I)+|I|\epsilon_N]
   \le \frac{\|\phi_a\|_{\ell^2}^2}{D_n(d)}
       [6+|I|\epsilon_N]. \tag{4}
\]
Here the same mass is used in both source lines and the sea. No parameter in the spatial profile is averaged. In the cubic cube, at every real \(|m|\le M/\beta\) in the angular interval, the pinned signed tangent gives \(p_o''(\tau)\le C_M[1+V(1+\log\beta)^2/\beta]\). Thus (3) is a pointwise finite-cutoff estimate at any designated mass in that range. At fixed physical side \(\ell=aN,\ d\sim s/a\), it is \(O_{\ell,s,\phi}(a^{-2}+a^{-6}(1+\log\beta)^2/\beta)\). The stronger pressure statement (4) still costs \(O(a^{-2}\|\phi\|_{L^2}^2/s)\) for a fixed interval when evaluated at separated physical times, since \(a^3\|\phi_a\|_{\ell^2}^2\to\|\phi\|_{L^2}^2\). The factor in the physical scalar multiplies each slice by \(a\) when integrating time; the spatially summed \(A_\phi\) itself has no \(a^3\) normalization. An actual source matching factor multiplies these covariances by its square. Formula (4) does not select a prescribed Ward root. Neither formula furnishes the order-one physical Laplace budget there or the D10 volume limit.

[Native pressure slope cap, lines under §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/team_20261124/b08/mass_convexity.md). [Pointwise critical-band curvature at fixed stiffness and physical vacuum, lines 44–66](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_integrated_sea_zeros.md#L44-L66).

The accompanying exact rational free Wilson replay evaluates the complete log-mass Hessian and tests all 540 coordinatewise Fourier comparisons on two finite all-AP shapes. Run `python3 -I -B check_symbol.py`. This checks normalization and directional signs on these fixtures. The argument above proves the finite interacting comparison. No Lean declaration was added.

## Local consequence of the matched positive-sea two-loop theorem

There is a stronger estimate on a fixed positive bare-mass interval \(I=[m_1,m_2]\subset(0,1/2592]\) of the running cubes. The two marked masses equal the sea mass. Write \(J_z=(x/2)\operatorname{tr}(D_m^{-1})_{zz}\), \(S_m(q)\) for the covariance symbol of \(J\) under the original positive gauge marginal, and
\[
 K_m(q)=\mathbb E J_0-\frac{x^2}{2}
       \sum_z e^{-iq\cdot z}\mathbb E\,\operatorname{tr}
          [(D_m^{-1})_{0z}(D_m^{-1})_{z0}].
\]
Then \(F_o(q)=K_m(q)+S_m(q)\) exactly and \(S_m(q)\ge0\). All spatial and temporal loops share the same gauge field. The cutoff-uniform accretive floor \(\operatorname{Re}D_m\ge m_1 I\) holds on every field in this interval. Conjugating by the exponential of a sufficiently small fixed multiple of periodic graph distance gives a bound \(C_I e^{-c_I\,\operatorname{dist}(0,z)}\) for either propagator block, uniformly over the cutoff. The kernel in the sum is real and even after averaging, by \(\gamma_5\)-Hermiticity, cyclic trace and translation invariance. For centered representatives of lattice \(z,q\), the elementary inequality \(|1-\cos(q\cdot z)|\le C |z|^2\sum_\mu|e^{iq_\mu}-1|^2\) gives
\[
    |K_m(q)-K_m(0)|\le C_I\widehat q^2,\qquad
    0\le S_m(q)\le S_m(0)+C_I\widehat q^2+\epsilon_N,\qquad
    \widehat q^2=\sum_\mu|e^{iq_\mu}-1|^2. \tag{5}
\]
The last inequality uses (1). On this strictly positive interval the seam argument itself holds on every field with fixed decay exponent \(c_I\). The angular exceptional comparison is unnecessary there.

The exact zero mode is \(S_m(0)= x^2 V^{-1}\operatorname{Var}_{m}(\partial_m\log p_m(U))\). The same-sea November computation proves \(\int_I S_m(0)\,dm=o(1/\beta)\) on the running cubes. For any real lattice profiles \(f,g\), positivity of \(S_m\), Parseval and \(2|\operatorname{Cov}|\le\operatorname{Var}(f)+\operatorname{Var}(g)\) now bound the absolute gauge covariance of the two marks by
\[
 \tfrac12(S_m(0)+\epsilon_N)(\|f\|_2^2+\|g\|_2^2)
       +\tfrac12 C_I(\|\nabla_{\rm lat} f\|_2^2+\|\nabla_{\rm lat} g\|_2^2).
\]
Take \(f_z=a h(at)\phi(a\mathbf y),\ g_z=a k(at)\psi(a\mathbf y)\), with smooth compact physical spatial profiles and temporal profiles separated by \(s>0\) on the circle. Each squared lattice norm is \(O(a^{-2})\), while the unscaled squared lattice gradient norm is \(O(1)\). The one-loop term between these supports has no diagonal contact and costs \(O_I(\|f\|_1\|g\|_1e^{-c_I s/a})\). Consequently the *full centered* physical scalar covariance satisfies
\[
    \int_I |H_o[f,g]|\,dm
       \le O_{I,\phi,\psi,h,k}(1)+o_{I,\phi,\psi,h,k}(a^{-2}/\beta). \tag{6}
\]
For an individual time separation \(d=\lfloor s/a\rfloor\) with \(s\le\ell_t/2\), take \(\psi=\phi\) and choose normalized smooth nonnegative temporal bumps supported on two fixed intervals whose pairwise separations lie in \([s/4,3s/4]\). Their sampled quadrature integrals tend to one. The native centered folded covariance is nonnegative and decreasing through the midpoint, so \(C_d(\phi)\) is bounded by their averaged scalar reading divided by the quadrature integrals. The mass-integrated bound (6) then holds also for \(C_d(\phi)\) and its one-way Laplace budget at \(s\). This gain concerns a fixed strictly positive interval of bare masses. The unknown rate in the covariance of the homogeneous loop, the prescribed running Ward mass and cutoff-uniform positive-time control remain separate.

[Actual mass-integrated variance on the common positive sea, equations (4)–(5), lines 90–103](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a087f7ffdfee59c18368c24a160109bbba025455/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L90-L103). [Subsequent negative-sea positive-valence result, lines 105–116](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/754083e61b016004fcf2ecfa3fafdd1ecddb4b28/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md#L105-L116).

Independent internal AI scope review by OpenAI Codex, `seam_audit`, checked equations (1)–(6), the exact contacts in the seam switch, the exceptional undivided borders, the source identity for the positive-sea variance, the rectangle/cube distinction and the 540-comparison replay. The reviewer found the cutoff-uniform budget at the physical Ward mass unresolved.
