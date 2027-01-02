# Inverse-mass wave obstruction from native centered resolvents and averaging variance

Issue 305, adjoint overlap U04/U16/U17. Input `0aaaa2bcfc610ded9eafad8036c438bb4ea571a0`. Li Botao, operator; OpenAI Dot, 2 January 2027. This is a perturbative statement for the original fixed-ratio auxiliary scheme, at sufficiently large permitted odd ratio and fixed averaging orders. It concerns the proposed *pointwise* smoothing shortcut of [previous centered-pullback note](overlap_native_centered_pair_pullback_jan02.md), not the validity of the continuum theory or the possibility of an averaged source estimate. No U1 score claim.

## 1. Exact positive mass contraction with the actual centered contact

Use [Words (2),(4)](overlap_occupied_words_dec24.md), [Readings (1)](overlap_occupied_readings_dec24.md), and the actual half overlap from the original measure. For a uniform real bare centered mass parameter \(0<m<1\), let \(K_m\) be the source matrix in unscaled centered ket coordinates, before the \((1-m)^{1/2}\) rescaling of Words (4). The normalized matrix is exactly

\[
 K_m=\frac{D_m^{-1}-I}{1-m},\qquad D_m=D+m(I-D),
\]

since the physical centered two-source is \(D_m^{-1}-I\). On every regular mode, with \(K_0=D^{-1}-I\), it equals \(K_0(I+mK_0)^{-1}\). The GW half-overlap is normal with spectrum on the circle centered at \(1/2\), so \(K_0\) is anti-Hermitian off its singular modes. For eigenvalue \(i b\), \(m\operatorname{Re}(i b/(1+i m b))=m^2b^2/(1+m^2b^2)\in[0,1]\). On an exact zero mode of \(D\) the above formula for \(D_m\) gives \(K_m=1/m\) directly. Consequently

\[
                   0\le m\operatorname{Re}K_m\le I.                  \tag{1}
\]

Here \(\operatorname{Re}\) is the Hermitian part of a matrix, no commutation with the external test is required. In particular the mass regularizes zero modes algebraically; no positive physical spectral gap is assumed. The microscopic positive-mass Pfaffian and normalized auxiliary gauge kernels give a positive averaging law. Only a local neighborhood of the flat periodic auxiliary fiber is needed below; no assumption that this neighborhood has a fixed interacting probability is used.

For finite depth \(N\) set \(M=L^N\) and \(m=\mu/M\), where \(\mu>0\) is the original mass parameter in terminal units as in [Tree (1)](overlap_window_tree_dec25.md). Remove every fitted wave multiplier temporarily and denote the actual composite spin-blind column by \(B=S_0\cdots S_{N-1}\), \(\widetilde B=\sqrt M B\). Each centered two-source pushes through as \(BK_m B^*\), because the centered characteristic coefficient transforms homogeneously and \(C\) commutes through the real paired columns. Thus (1) gives

\[
   \mu\operatorname{Re}\langle v,BK_mB^*v\rangle
        \le \|\widetilde B^*v\|^2\le\|v\|^2.                    \tag{2}
\]

This is per history, including the original shared tags. At the flat *periodic auxiliary* constant external wave of unit norm, the free bare zero mode has \(K_m=1/m\) and the centered uniform block probabilities partition unity. Therefore both inequalities in (2) are equalities at the zero gauge perturbation, for every fixed positive \(\mu\). This use of a periodic auxiliary test to compute the flat Taylor data is precisely the one in [Loop §§1–3](overlap_window_loop_dec25.md); it is not a replacement of the physical antiperiodic spin law.

## 2. Exact lower bound for the same-root path variance

At one fixed stage of the native gauge history, work in its linear root-fixed slice at flat coarse field. The Hessian in November [§7.3 (7.1), Theorem 8.1](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), with the original frozen modes of [Stationary history §2](overlap_schedule_stationary_dec26.md), has quadratic form \(\langle d_1 a,Hd_1 a\rangle+\kappa\|Q_1 a\|^2\), up to fixed normalization constants. Higher classical/loop terms do not enter this Hessian. \(H\) is bounded independently of \(L\) at fixed admitted smoothing index, and \(Q_1\) is the actual local rooted predictor differential. Consider divergence-free oriented one-chain currents \(J\) (closed rectangular loop currents in the counting inner product, **not curl-free cocycles**) supported in a fine box of side \(C_J L\) around one coarse root. Quotienting by internal root-fixed gradients leaves both the quadratic form and \(J\cdot a\) unchanged: the latter by zero boundary of the oriented chain. The linearized gauge covariance of every actual predictor row is \(Q_1d_0\varphi=d_0^c(\varphi|_{\text{roots}})\), since its endpoints are the coarse roots (differentiate the exact root-frame transformation in November §7.1 / Stationary §2). Thus for root-fixed \(\varphi\), \(Q_1(a+d_0\varphi)=Q_1a\), and \(d_1d_0=0\) preserves the curvature part. This justifies returning the variational trial to the actual tree slice without changing its cost. Let \(P\) be the orthogonal projection, within the span of those divergence-free oriented chain currents supported in that box, onto the kernel of the restriction of \(Q_1\). This restriction has rank at most a constant \(R_J\) independent of \(L\) and the period: only the finite number of coarse predictor rows whose fixed-width stencils read that box can contribute. The variational formula for the actual conditional covariance yields

\[
   \mathbb E (J\cdot Z)^2\ge c_J\|PJ\|^2                    \tag{3}
\]

for the unit inverse-coupling covariance (the physical noise covariance is divided by \(\beta_{s+1}\)). Indeed choose the trial one-cochain \(u\) proportional to \(PJ\); it has \(Q_1u=0\) and \(\langle d_1u,Hd_1u\rangle\le C_J\|u\|^2\) by the uniform metric and fixed difference norm. Return this trial to the actual tree slice by the root-fixed gauge if needed. The lower bound makes no upper claim about the tree-slice covariance, whose constants may depend strongly on \(L\). Color covariance at the flat field makes the inverse Hessian a tensor with the identity on its orthonormal Lie coordinates. The adjoint sum of squared generator actions is 8 in the paper's normalization, as in [Gauge §3](overlap_window_gauge_dec25.md); it turns (3) into the same lower bound, times a fixed positive constant, for variance acting on any unit spin-color vector.

The actual smearing of a terminal constant vector at one step is a convex average of color transports. The normalized transpose \(\sqrt L S_s^*\) has coefficients \(L^2 w(x-Ly)\) times the average over coordinate path orders. For fixed fine site \(x\), use probabilities \(\rho_{y,\pi}=L^4w(x-Ly)/24\), whose sum is one. Writing a coarse vector \(u_y\) and all actual unitary path matrices \(T_{y,x,\pi}\), the identity for a convex average gives the *exact* loss

\[
 \|u\|^2-\|\sqrt L S_s^*u\|^2
 =\frac1{2 L^4}\sum_x\sum_{(y,\pi),(y',\pi')}
  \rho_{y,\pi}\rho_{y',\pi'}
  \|T_{y,x,\pi}^*u_y-T_{y',x,\pi'}^*u_{y'}\|^2 .          \tag{4}
\]

The first (single-factor) term in the variance expands to \(\|u\|^2\) by \(\sum_xw(x-Ly)=1\). No disjoint-path or independent predictor approximation is made.

For a lower bound retain just two orders with common first axis 1 and last axis 4 and exchanged middle axes 2 and 3, at the same root \(y\). Restrict the displacement \(x-Ly=z\) to positive central coordinate intervals of lengths fixed fractions of \(L\), with both \(z_2,z_3\ge L/16\) and all \(z_i\le L/8\) (enlarge the initial threshold to account for rounding). Their linear transport difference is the closed rectangle current \(J_z\) in the 23 plane, translated to slice \(z_1\), with squared norm at least \(cL\) and at most \(CL\). Different \(z_1\) slices use disjoint oriented edges. With the original fixed number of probability-box convolutions, \(w(z)\ge c_J L^{-4}\) on this central box: in one dimension choose the first \(j-1\) summands in an interval of width \(c L/j\) around zero and solve for the last within its block. Also \(w(z)\le L^{-4}\) everywhere, by convolution with probabilities. Define a positive finite matrix on closed currents at that root,

\[
                 T=\sum_{z\ {\rm retained}} L^4 w(z)^2 J_zJ_z^* .
\]

It has \(\operatorname{tr}T\ge c_J L\). Restricted to a fixed \(z_1\) slice the trace is at most \(C_J\): at most \(C L^3\) displacements, each weight at most \(L^{-4}\) and squared norm at most \(CL\). Because the slices are mutually orthogonal, \(\|T\|\le C_J\), uniformly in \(L\). In particular the finite-rank projection lost in (3) cannot remove the trace growth:

\[
                  \operatorname{tr}(PT)\ge c_J L-C_JR_J.           \tag{5}
\]

This establishes a positive lower bound on the actual same-root path part of the averaged second-order loss, \(c'_J L-C'_J\), at unit covariance, with the fixed factor \(24^{-2}\) and the above color factor absorbed. The weights and route distinctions are those in the original column, not chosen for a new gauge law.

For the full composite, propagate a fixed unit terminal constant vector by the successive \(\sqrt L S_s^*\). The total squared-norm loss telescopes as the sum of the nonnegative losses (4). In perturbation amplitude \(\varepsilon\), at zero gauge each propagated vector is the correctly normalized constant at that level. In the retained same-root route difference the first-order perturbation of the propagated vector cancels, since the two transports at zero both equal the identity and their input is the same root vector. The new independent stationary Gaussian innovation contributes variance (3), regardless of the affine prolongation of earlier coarse perturbations. Thus, on the common *formal stationary Gaussian history*, the coefficient of \(\varepsilon^2\) in the full squared-norm loss is at least

\[
       (c'_J L-C'_J)\sum_{s<N}\beta_{s+1}^{-1},                  \tag{6}
\]

using the actual conditional Gaussian covariance at that scale. This is a statement about derivatives at the physical flat identity germ, not a claim that the actual interacting history has typical large path variance or that its bare four-mode measure is uniformly concentrated there.

## 3. Whole finite-depth coefficient identity, with the infrared removal

A first-order matrix inequality at fixed positive mass cannot by itself identify the inverse-mass Taylor coefficient at zero mass. For instance \(K=(\mu+i\varepsilon)^{-1}\) saturates (2) at zero perturbation but its \(\varepsilon^2\) coefficient in \(\mu\operatorname{Re}K\) diverges as \(\mu\downarrow0\). We use the following finite-depth auxiliary infrared removal to prevent this failure. The coefficient under discussion is the exact first-order covariance coefficient of the original Loop/Pole scheme (not the full finite-coupling bare response).

Fix a finite depth \(N\) and an auxiliary terminal side \(R\), so the level \(s\) side is \(RL^s\). Let \(\mathscr G_R=(\mathbb Z/R)^4\) translate by terminal cells; its level \(s\) action is translation by \(L^s\) sites. On the flat conditional gauge covariance at that level use

\[
        P_{0,s}=R^{-4}\sum_{y\in\mathscr G_R}U_{L^s y},
\]

where \(U\) is translation on the fine link coordinates in the repeated tree slice, with a fixed tree prescription translated by terminal cells, so the terminal translations preserve the slice exactly. Loop §2 proves the conditional coefficient is independent of internal root-fixed tree gauge; thus this permitted repeated slice computes the actual coefficient. For signed axis symmetries one may transport that prescription by the symmetry, or use its covariant average, with the same coefficient. The deletion is performed at fixed depth only, before passing to the cover; no depth-uniform norm for this projected covariance is used. Remove the trivial terminal translation sector of every linear Gaussian innovation by \(1-P_{0,s}\), keeping the actual covariance on the complement. This is an explicit removal of the finitely many alias momenta \(p_\nu=2\pi l_\nu/L^s\), \(0\le l_\nu<L^s\), with the entire color and site fiber; the number is fixed at fixed depth, not proportional to \(R\). It is invariant under pair flips. All flat linear stationary maps and block columns intertwine these translations. Thus a single surviving innovation and all of its linear images carry a nonzero terminal Bloch momentum. Starting from the constant terminal external mode, a first-order gauge vertex therefore takes a fermion to a nonzero terminal Bloch sector, with no free zero momentum on *any* intermediate lattice. This deals simultaneously with all aliases at all remaining widths; deleting only one fine-lattice zero momentum would not suffice.

Use a common perturbation parameter \(\varepsilon\) for a finite stationary history: conditional on the coarse perturbation, take the stationary fine mean prescribed by (7.1) and the centered linear innovation of covariance \(C_{\rm id}/\beta_{s+1}\), with the above deletion. Take these independent Gaussian innovations successively and, if desired, truncate the normals symmetrically at \(\varepsilon^{-1/4}\) to stay in the admissible analytic charts at this fixed finite regulator; the truncation changes no Taylor coefficient. The degree-two stationary dependence on the coarse field is retained, not reset at each level. The exact auxiliary column is evaluated on these fields. The empty coefficient is the original microscopic scalar by Readings (1), so any normalized positive scalar/gauge weight can be used in applying (2). At \(\varepsilon=0\) the inequality is saturated on the constant external mode pointwise in the history and every tag. Its real difference has zero first variation for each perturbation (apply both signs of \(\varepsilon\)). Thus the coefficient of the saturated comparison after a normalized positive average is unaffected by the first-order density score or cubic action weight. Equivalently, the first gauge derivative of the empty-coefficient scalar is a color-invariant linear covector at the flat point and is zero; its second-order part cancels out of a normalized two-source quotient. The quadratic velocity of a change between tree charts is handled by the color covariance in Loop §2. These are the same cancellations as in that exact local covariance calculation. The perturbation parameter is only for extracting the first-order covariance coefficient, with the given fitted \(\beta_{s+1}\)'s in the innovation covariance; it is not a refit of the physical P gauge law.

Here is a direct way to control the entire coefficient after this removal, including the inherited terms. At finite depth expand the **single** bare-centered matrix and the composite wave-free column,

\[
 B(\varepsilon)=B_0+\varepsilon B_1+\varepsilon^2B_2+\cdots,
 \qquad D(\varepsilon)=D_0+\varepsilon D_1+\varepsilon^2D_2+\cdots .
\]

All the stationary maps, their first two jets, and the bare overlap jets are evaluated in their actual order on this history. Write \(G_m=D_{m,0}^{-1}\), \(m=\mu/M\). From (1) of this note the actual ket-centered source derivatives are exactly

\[
 K_1=-G_mD_1G_m,\qquad
 K_2=(1-m)G_mD_1G_mD_1G_m-G_mD_2G_m.                \tag{7}
\]

The second-order coefficient of the terminal centered covariance is therefore the sum

\[
 B_0K_2B_0^*+B_1K_1B_0^*+B_0K_1B_1^*
       +B_2K_0B_0^*+B_0K_0B_2^*+B_1K_0B_1^*,              \tag{8}
\]

averaged with the joint stationary innovations. Here \(K_0\) in (8) denotes the **flat positive-mass centered** matrix. This expansion accounts for the full composite derivative (each \(B_i\) is the derivative of the whole ordered product). In particular it does not discard the inherited four-slot terms merely because a gauge fluctuation was created at a finer level; their effect on this ordered two-source quotient is included by the exact original composition. Disconnected scalar terms cancel in the normalized quotient as in Loop (1).

For the constant external wave, \(B_0^*v\) is \(M^{-1/2}\) times the corresponding fine constant wave and \(G_m\) on that wave is \(M/\mu\). In (8), multiply the coefficient on both sides by the flat inverse \(\mu I\). The two outer poles of the first term cancel exactly. The remaining internal resolvent there is at a nontrivial terminal Bloch label by the removal, or is absent in the direct \(D_2\) term. In the two mixed terms there is only one outer pole; the other inverse is internal at the same nontrivial label. The \(B_2\) terms have only the single flat outer pole; and \(B_1K_0B_1^*\) has no outer pole. Hence the resulting inverse variation is analytic at \(\mu=0\) at each fixed finite cut torus. The Hermitian part of the massless inverse variation at external zero in fact vanishes before averaging, by the bare GW identity. Let \(P\) project onto the free bare zero momentum subspace and write \(A=D_0|_{P^\perp}\), \(Y=(1-P)D_1P\), \(X=PD_1(1-P)\). The deletion gives \(PD_1P=0\) since a first-order link fluctuation carries nontrivial terminal label. The half overlap obeys \(D+D^*=2D^*D\); its linear mixed block gives \(X+Y^*=2Y^*A\), and its quadratic zero block gives \(\operatorname{Re}(PD_2P)=Y^*Y\). Also \(\operatorname{Re}A^{-1}=I\). Thus \(XA^{-1}Y=2Y^*Y-Y^*A^{-1}Y\) has Hermitian part \(Y^*Y\). After multiplying by \(-\mu^2\) as above, only the first term of (8) survives at \(\mu=0\); up to the positive factor M its zero-momentum block is the Schur coefficient \(PD_2P-XA^{-1}Y\), whose Hermitian part is zero. The pair-flip and centered axial symmetries also kill the full averaged vector constant, as in Pole §3; the removed sector preserves both. This removes the possible constant term producing the toy \(1/\mu\) divergence in the real mass test. No assumption that the perturbed operator has a nonzero massless inverse is used. With \(\delta K\) the order-\(\varepsilon^2\) coefficient, and \(R^{\rm full}=-\mu^2\delta K\) at the constant wave,

\[
        -\lim_{\mu\downarrow0}\mu\operatorname{Re}\delta K
           =\operatorname{Re}\partial_\mu R^{\rm full}(0,0).            \tag{9}
\]

In particular a sign for the saturated inequality is a sign for the **inverse-mass** coefficient, not the raw separate propagator test at nonzero external momentum.

We justify here the finite-volume→cover limit of this scalar read. At fixed depth the stationary jets and block/path jets are finite compositions of the original exponential kernels and the actual fixed-radius covariance maps, with bounds independent of \(R\), possibly growing with \(N,L\). Bare overlap derivatives at the flat point have the same bounded moments by the Wilson gap. The free half overlap satisfies \(\|D_0(p)^{-1}\|\le C(1+|p|^{-1})\) on the centered free cube away from zero. At \(\mu=0\) an internal mass derivative costs at most two such inverse factors. Thus after the external cancellation and the first mass derivative, every term of (8) is bounded by a finite sum of actual alias terms with envelope

\[
 C_{L,N}\left(1+\sum_{\ell}\frac1{|p_\ell(k)|^2}\right).
\]

There is at most one internal fermion line in each term of (8), since there is only one Gaussian covariance contraction; this is the crucial benefit of expanding the complete original composite instead of asserting a norm on a modified long-range four-slot array. \(k\) is the terminal Bloch momentum and \(p_\ell(k)\) its induced fine alias. For fixed depth, nonprincipal aliases have positive distance from the bare zero near \(k=0\), while the principal alias is \(k/M\). All other coefficients are bounded in norm, and the stationary innovation covariance is bounded at each fixed ratio. Hence the envelope is integrable in four dimensions, with fixed-depth constant \(C_{L,N}\). The shell estimate

\[
    R^{-4}\sum_{0<|k|<\delta}|k|^{-2}\le C\delta^2
\]

follows by counting \(O((Rr)^4)\) lattice points on shells \([r,2r]\) for \(r\ge c/R\). Riemann sums converge away from zero and this bound sends the omitted ball to zero. The deleted sector is exactly the omitted zero Bloch point, which has no cover measure. At fixed positive \(\mu\) the removed covariance contribution is \(O_{L,N,\mu}(R^{-4})\), also with any fixed mass derivative at positive \(\mu\). At a fixed local coefficient the covariance entries change by \(O_{L,N}(R^{-4})\): the removed translation projection has diagonal \(R^{-4}\) on each site residue and the actual conditional covariance commutes with it and is bounded, so Cauchy–Schwarz gives this entry bound. Local Taylor kernels have summable moments. We **do not** assert a uniform summed connected norm of this projected covariance or a \(\mu\)-uniform \(O(R^{-4})\) bound on an uncut finite-volume zero momentum pole. The scalar read with all inherited terms is controlled instead by (7)–(8) and the integrable shell estimate. Constants growing with finite depth are harmless because for each finite depth we first pass to the cover in that coefficient. On the cover the derivative is the usual soft inverse-mass derivative: the same internal resolvent bound applies with external momentum tending to zero (shift of the integrable pole and the direct regular terms); first remove a small ball around the internal pole, use continuity outside, and then the uniform integrable bound inside. Thus (9) matches the order of the constant cover reading in Loop/Pole, not an additional uniform bound on a physical finite-torus zero pole.

## 4. Consequence for the full summed unsubtracted mass readings

At fixed finite depth and cover, exact repeated centered substitution gives the full coefficient (8). Its coefficientwise computation by local eliminating steps is precisely Loop (1)–(3): expand the same exponential before the local linear map; first-order existing corrections transfer by (1) with the disconnected product removed, and the local two-jet covariance contributes (2). The nonlinear stationary mean is the one used in Tree and Stationary, so its quadratic derivatives are included, not an alternative background field. The beta weights on the noise factors are the actual fixed coefficients; scaling all covariances by the common formal parameter \(\varepsilon^2\) makes the Loop recursion linear in those first-order corrections. Exact composition is the reason all inherited \(W,V\) terms participate in (8). This argument concerns the specified perturbative Loop coefficient, not the equality of an auxiliary Gaussian process to the full interacting gauge measure.

To identify its normalization, first perform the actual first-order Loop wave and source subtractions. They give a normalized terminal response with actual residual \(W_0,V_0\). Undoing a mass subtraction \(\alpha_s\) replaces the mass parameter by \((1+\varepsilon^2\alpha_s)\mu\) at that order: before subtraction the normalized constant mass reading is \((1+\varepsilon^2\alpha_s)F\), and scaling it back affects the other first-order terms only at second covariance order. Scalar mass parameter changes compose through homogeneous centered substitution. Undoing a wave \(\zeta_s\) multiplies the two-source by \(1-\varepsilon^2\zeta_s\), because the column multiplier is \(e^{\varepsilon^2\zeta_s/2}\) on each of its two external slots. Hence it multiplies the inverse two-source by \(1+\varepsilon^2\zeta_s\). Both scalings are independent of the gauge arguments. The fixed terminal tree inverse has constant mass derivative one; therefore the inverse-mass coefficient of the entire wave-free, unsubtracted source is

\[
   \operatorname{Re}\partial_\mu R^{\rm full}(0,0)
      = \sum_{s<N}(\alpha_s+\zeta_s)+E_{0,N}
      = \sum_{s<N}a_s+E_{0,N}.                              \tag{10}
\]

The residual \(E_{0,N}\) is the separate inverse mass derivative of the *normalized* terminal \(W_0,V_0\) correction, not the mass-minus-kinetic difference. Pole §3 proves that each resulting derivative of \(R\), including the two-external-leg contractions of a four-slot term and the remaining internal \(|k|^{-2}\) mass derivative, costs at most \(C_L/x_0\); its proof removes the outer free poles exactly and bounds the internal shell. Thus \(|E_{0,N}|\le C_L/x_0\) uniformly in finer depth, using the original Loop (4) bounds. This is the only terminal endpoint remainder in (10); no error growing with depth has been hidden in the finite-depth cover limit.

At finite cut regulator compare (2) with its exact equality at zero gauge, average with the positive law and extract the coefficient of \(\varepsilon^2\). By (4)–(6) the right side loses at least the sum of the same-root route variances. The normalized weight of the gauge history does not affect the derivative of this saturated difference. Thus \(\mu\operatorname{Re}\delta K\) is at most the negative route sum for every fixed positive \(\mu\). Apply (9) and the just established cover limit. The variance lower for each fixed-depth stage converges to (5): its oriented loop currents have fixed local support and the removed covariance entries vanish as above. All the inequalities remain in the same real source direction. Together with (10) this gives

\[
           \sum_{s<N} a_s\ \ge (c'_J L-C'_J)\sum_{s<N}\beta_{s+1}^{-1}-C_L/x_0 .          \tag{11}
\]

The constants multiplying the sum are the native variance constants of §2, independent of finer depth and stage at fixed smoothing index and ratio: the metric bound is the pre-ratio Theorem 8.1 bound, the predictor row count is fixed by its finite-radius stencil, and the averaging weights are fixed. Fixed-depth limits in §3 introduce no depth-dependent error in this inequality. Choose a permitted fixed odd \(L\) sufficiently large that \(c'_J L-C'_J>0\); the existing choices of delay and starting coupling may be made after that ratio. On the original fixed-ratio trajectory \(\beta_s\le C(x+s\ell)\), so the sum on the right diverges with depth. In the perturbatively matched fixed-ratio scope of Witness/Match, the preceding centered-pullback note identifies \(\sum a_s+O(1)=\log(e^{\sum z_s}\prod\lambda_s)\), its error uniform at fixed starting level. Consequently this product is unbounded for the sufficiently large fixed-ratio choice, ruling out the proposed *pointwise* stronger zero-mode smoothing inequality on the actual smooth magnetic subfamily of that note. This is not an assertion that the same averaged compression fails. It cannot be used to change the original physical source normalization or assume a different actual regulator fit.

**Scope.** The inequality is at the first-order covariance level of the pinned actual fixed-ratio Loop/Pole and Stationary construction, with their original metric and local-kernel hypotheses. Relating it to the exact fitted product uses the summable Match/Witness comparison in their declared scope. The result obstructs only the all-histories pointwise smoothing shortcut; it does not disprove the full marked-source construction, averaged positive measure estimate, continuum theory, or U1. No score change.

Replay: `python3 -I -B check_native_inverse_mass_route_variance_jan02.py`. Output: `PASS: 28 centered positive-mass eigenvalue tests, 9 exact weighted path-trace factorizations, matched-weight route variance, 32 exact GW zero-block Schur checks.` The eigenvalue checks are floating diagnostics; the path-trace, variance and GW block checks use rational/integer arithmetic. This replay does not uniformly compute the actual finite RG loop coefficient. The sign mechanism (11) is the analytic perturbative comparison with its stated original source inputs.

Input blob pins on `0aaaa2b`: Pole `4aeccfbd196154aa6a6885ee2e334b5fca5e0674`; Loop `adfd5193f2963937adb8c996f1ea587c3362ee59`; Gauge `25bba83cdbfe256887b59afe61ea52c6561beb53`; Match `e3d30da0d8f82675dcd1fe6be16ec830ece9209b`; Stationary history `2aed01970a66f66d323d33ed362d1e66aabe5280`; Words `72170af7001bbbb355ebe1409d7f09eb4df5b1f1`. Internal OpenAI Dot parent review accepted the perturbative pointwise shortcut obstruction at the stated fixed-large-odd-L scope, not averaged nonvanishing or a grade change, and independently reran the finite mass/route diagnostics.
