# Native AP band has two Majorana vacuum factors: drift averaging can still screen the odd current

Goal: test whether sign symmetry, mean balancing or improved fixed separation smearing could recover nonzero propagation from the previous thermal-width near-pole band. Exact statements here separate (i) algebra on the **actual native reducing angular profile family with its complete complementary Pfaffian retained**, (ii) a positive local iid or correlated transfer diagnostic for the missing profile law, and (iii) the unresolved signed/unrestricted gauge mass history. In particular the model in (ii) does not assert independent native fine gauge links or a typical flat cap.

## 1. Exact two-factor Majorana counting, current contact and signed pressure separation

On each true slice let \(U_1(t)=e^{\theta_tT_1}\), \(U_2(t)=e^{\theta_tT_2}\) with their actual adjoint transports, \(U_3=e^{\varphi T_3}\), \(\varphi=2\pi/N\), \(U_4=I\). Spatial profiles are homogeneous but \(\theta_t\) is variable and need not have a small derivative. The chosen geometry is genuinely nonflat for nonzero \(\theta_t\), and no free spatial field is inserted. Use \(a_t=1+m+1-\cos\theta_t>0\). This refers to the same prescribed negative near-logarithmic-pole \(m\), not a site-dependent modification of the native regulator. The actual Wilson spatial kinetic leaves invariant, for **every** \(t\), the sector at physical first spatial Fourier momentum \(p_3=\varphi\) with color \(w_+=(e_1+i e_2)/\sqrt2\) and \(\gamma_1\gamma_2=+i\), and its paired sector \(p_3=-\varphi,w_-,\gamma_1\gamma_2=-i\). Each contains both \(\gamma_4=\pm1\) spin orientations. In these components the two complete time operators are \(L_\pm=\operatorname{diag}(a_t)-S_\pm\), with \(S_- =S_+^T\), \(S_\pm^N=-I\). Use the original AP sign. The complementary spin/color/spatial modes remain present and are not assigned an inverse when they are singular.

The Majorana skew form couples \(p_3\) to \(-p_3\) by translation, \(w_+\) to \(w_-\) by the adjoint color bilinear, and \(\gamma_1\gamma_2=+i,\gamma_4=\sigma\) to \(\gamma_1\gamma_2=-i,\gamma_4=-\sigma\) by the true \(C\)-transpose identities. The restricted charge pairing is nondegenerate: all other sectors are orthogonal to it by these labels. There are therefore precisely **two** paired Gaussian blocks on this reducing subspace, not one. Their paired skew matrices have offdiagonals \(L_+\) or \(L_-\) up to the fixed basis/charge constants, and \(\det L_\pm=1+A\), \(A=\prod_{t=0}^{N-1}a_t\), by the AP full-cycle permutation. In the original real oriented Pfaffian the band factor is \((1+A)^2\), with one field-independent orientation factor assigned to the complementary Pfaffian. The charge-space splitting is fixed by spin/color/Fourier labels for this whole profile family, not a variable sign chosen at each field. Thus no new square-root convention is needed.

Freeze a fixed finite stencil at each source mark (including temporal neighbors for the complete current); these few \(\theta_t\)'s agree with the earlier calibrated static geometry. The original current component \(\ell^\dagger(S_1-iS_2)\) at \(p_3=\varphi\), with its original conjugate curvature-gluino reader and \(\gamma_4\) selecting the oriented nonwrapping arc, hits just ONE of the two paired factors. The exact proportional dressed odd pin can instead be used with its known row factors. Wick/Berezin with the original negative exponent and current-first order gives the native contact \((L_\pm L_\pm^{-1})_{ts}=\delta_{ts}\); at distinct marks the exact AP Green factor is \(e^{D_2}/(1+e^{D_1+D_2})\), where \(D_1=\sum_{j\in\mathrm{ordered\ arc}}\log a_j\) and \(D_2\) is its complement, with the source index included as in the earlier AP geometric product. This proves the current row with both arcs and the same original mass. Consequently:
\[
  \text{band raw vacuum}=(1+A)^2,\qquad
  \text{band raw current}/(\text{fixed mark row factors})=(1+A)e^{D_2}.
\tag{1}
\]
In particular a one-scalar determinant toy deleting the second current-free paired factor would have a different normalized source law.

Let \(d\omega\) be any reference weight on this restricted homogeneous profile family, carrying the true coupled Wilson action whenever that family is used as a diagnostic. Keep the entire complementary physical Pfaffian \(p_{\perp}(\theta)\) as its original **possibly signed** weight. Define the actual mixed moments on that family
\[
 M_{ij}=\int e^{iD_1+jD_2}\,p_\perp\,d\omega,\qquad i,j\in\{0,1,2\}.
\]
The exact normalized current (with its known row factors removed) is
\[
 C=\frac{M_{01}+M_{12}}{M_{00}+2M_{11}+M_{22}},
\tag{2}
\]
provided the same original signed denominator is nonzero. This retains all AP sectors and the summands of the Pfaffian; dividing by the static restricted vacuum or by \(|p_\perp|\) would be a different problem. The homogeneous profile family has zero full-dimensional fine Haar measure, so (2) alone is not an occupation estimate or an unrestricted result. It identifies the precise **two mixed-vs-three diagonal** moment gap a same-history shell supplier would have to control, including signed cancellations. Known gauge/color conjugations, center changes and spatial reflections can transform the bands or swap arcs but do not invert the scalar Wilson deficit \(1-\cos\theta_t\); they provide no automatic map \(D_j\mapsto-D_j\).

## 2. Exact local iid diagnostic with both real AP vacuum factors

Assume only for the diagnostic that after retaining the same two **band** charge factors, the remaining positive reference on local \(a_t\)'s is a common iid law. It is not an assumption about the usual Wilson Haar measure or about \(p_\perp\). Let \(n_1+n_2=N\) be arc counts and \(x=\log\mathbb Ea\), \(y=\log\mathbb Ea^2\), \(\Delta=y-2x\ge0\). Keeping both physical Pfaffian factors and the same ordered current coefficient (1) gives exactly
\[
 C_{\rm iid}=
 \frac{e^{n_2x}+e^{n_1x+n_2y}}{1+2e^{Nx}+e^{Ny}}.
\tag{3}
\]
In contrast, the one-pair truncation would give \(e^{n_2 x}/(1+e^{Nx})\), which is exactly \(1/2\) when \(\mathbb E a=1\). It cannot be used to infer the real retained Majorana band's outcome.

For **every** \(x\) at given \(\Delta\),
\[
 C_{\rm iid}\le 2\exp[-\tfrac12\min(n_1,n_2)\Delta].
\tag{4}
\]
If \(y\ge0\), divide by \(e^{Ny}\): the two exponents are at most \(-n_2\Delta/2\) and \(-n_1\Delta/2\), since \(x=(y-\Delta)/2\). If \(y\le0\), divide by 1 and get the same respective bounds. At the pressure match \(y=0\), (3) is bounded below by \(\tfrac14\exp[-\tfrac12\min(n_1,n_2)\Delta]\), because its denominator is \(2+2e^{-N\Delta/2}\). Thus if the comparison family is allowed a deterministic multiplicative centering of \(a\), the pressure optimum is sharp to constants, not generally the moment sign \(\mathbb E[a-1]=0\) or \(\mathbb E\log a=0\). The upper applies to any additive mass choice too by recomputing its actual \(\Delta\). At a physical clock with \(n_1,n_2\gtrsim N\), nonvanishing after fixed bounded normalization requires at least \(\Delta=O(N^{-1})\); fixed-power recovery requires \(O((\log N)/N)\) in this diagnostic model. Preserving the finite known current stencils alters these transfer counts by \(O(1)\), and bounded deterministic \(a_t\) factors there only multiply the comparisons by bounded constants. All signs here are the native current-first AP signs on the retained scalar pair; the positivity assumption concerns only the diagnostic profile reference.

An actual local Haar reference that exhibits the obstruction without a fine flat cap is a single native SU(2) link with aligned staple \(h=\kappa I\), \(\kappa>0\) fixed. Its exact Wilson conditional Haar law has the \(q_0\) density proportional to \(e^{\beta\kappa q_0}\sqrt{1-q_0^2}\) on \([-1,1]\), with no angular cap. In the diagnostic identify the scalar covariant-angle shift \(a=1+m+2(1-q_0^2)\) (the same \(1-\cos\theta\) at \(q_0=\cos(\theta/2)\)), with \(|m|\le M/\beta\). For \(t=\beta(1-q_0)\) the density is proportional to \(e^{-\kappa t}\sqrt{t(2-t/\beta)}\,1_{[0,2\beta]}(t)\). Its bounded moments converge uniformly for \(\kappa\) on any positive compact interval to Gamma shape \(3/2\), rate \(\kappa\). Since \(a=1+m+4t/\beta-2t^2/\beta^2\), dominated convergence gives
\[
 \beta^2\operatorname{Var}(a)\longrightarrow24/\kappa^2,\qquad
 \beta^2\Delta\longrightarrow24/\kappa^2
\tag{5}
\]
uniformly in the stated \(m\)-tube. Thus even if one could use this actual one-link angular marginal at every independent effective clock step, the **double** AP Pfaffian would suppress the current by \(e^{-cN/\beta^2}\) at physical separation, regardless of deterministic mass centering. The local SU(2) Haar law and its thermal fluctuation size are actual; taking independent copies as a retained-time model is solely the counterexample to a proposed argument for recovery.

## 3. Narrow two-arc occupation in the raw law is not enough

One can choose the diagnostic mass by \(\mathbb E\log a=0\): the left side is strictly increasing in \(m\) on the tube, and \(\beta\mathbb E\log a=\beta m+6/\kappa+o(1)\) uniformly on a sufficiently wide tube. This is an explicit *test* of centroid tuning, not an assumption on the theory. The rescaled iid variable \(Z_t=\beta\log a_t\) has uniformly nonzero variance tending to \(24/\kappa^2\) and uniformly bounded third absolute moment. Indeed \(a_t\) stays in a fixed compact positive interval and \(\beta|\log a_t|\le C(M+t)\); its limit is \(-6/\kappa+4\,{\rm Gamma}(3/2,\kappa)\). Berry–Esseen for each arc, using any fixed \(L>0\) and \(n_j\asymp N\), gives
\[
 \mathbb P_{\rm reference}(|D_j|\le L)
 =\frac{2L\beta}{\sqrt{2\pi n_j}\,\sigma_Z}(1+o(1)).
\tag{6}
\]
The absolute Berry–Esseen error is \(O(n_j^{-1/2})\), smaller than the window term by \(O(\beta^{-1})\). On the iid reference the two arcs use disjoint variables; their balanced intersection has probability \(\asymp \beta^2/N\), with no local caps on a prescribed history. This is a quantified example where both directed nearpole windows have nontrivial *polynomial raw occupation*.

Under the same diagnostic model's correct **AP-vacuum tilt** \((1+A)^2\), that balanced event has probability instead at most \(C_L(\beta^2/N)e^{-cN/\beta^2}\): the weight is bounded by \((1+e^{2L})^2\) inside, while the exact denominator is at least \((\mathbb E a^2)^N\ge e^{N\Delta}\) because \(\mathbb E\log a=0\) forces \(\mathbb E a\ge1\). Thus a raw balanced-window lower probability or averaging over both signs before applying the physical Pfaffian cannot justify a nonzero native current. Fixed physical-time smooth smearing over a compact positive-separation range does not repair (4), which is already uniform when both arc lengths are \(\gtrsim N\). Resolving the actual problem requires the same-history signed pressure/returned-source moments (2), not just a marginal angular concentration inequality.

## 4. Positive correlated local transfer extension

The same pressure obstruction need not assume iid increments. Take a finite state, strictly positive, symmetric local transfer \(K(i,j)\) and positive symmetric edge factor \(a(i,j)\), and write \(T_\ell(i,j)=K(i,j)a(i,j)^\ell\). Edge log weights add exactly to \(D_1,D_2\), with no extra interface duplication. The reference cycle is a single coupled path, not two independently sampled histories. For site weights \(a_i\) use \(a(i,j)=\sqrt{a_i a_j}\); this is still an exact edge model, with the stated interface placement of the half weights. The analog of (1) and the same source normalization give
\[
 C=\frac{\operatorname{Tr}(T_0^{n_1}T_1^{n_2})+\operatorname{Tr}(T_1^{n_1}T_2^{n_2})}
          {\operatorname{Tr}T_0^N+2\operatorname{Tr}T_1^N+\operatorname{Tr}T_2^N}.
\tag{7}
\]
The trace identities follow by expanding the original cycle once and applying its marked edge weight on each correct arc. Let \(r_\ell\) be its Perron radius, \(P_\ell=\log r_\ell\), \(\Delta_P=P_2-2P_1+P_0\). With even \(N\), every diagonal trace is \(\ge r_\ell^N\) even if negative eigenvalues exist. Every mixed trace is nonnegative by its cycle expansion and \(\le d\,r_i^{n_1}r_j^{n_2}\) by symmetry/operator norm (state dimension \(d\)). Subtract the common \(NP_0\); the proof of (4) then gives \(C\le2d\exp[-\tfrac12\min(n_1,n_2)\Delta_P]\). The positive Perron test \(v=\sqrt{u_0u_2}\) made from endpoint Perron vectors and row Cauchy–Schwarz gives \(T_1v\le\sqrt{r_0r_2}\,v\), hence \(\Delta_P\ge0\). With strictly positive symmetric \(K,a\), equality forces \(a\) constant: equality on every row requires \(a(i,j)^2 u_2(j)/u_0(j)=(r_2/r_0)u_2(i)/u_0(i)\); symmetry reverses the last ratio. If any row is strict, testing with the positive left Perron vector gives strict inequality. Multiplying \(a\) by one positive scalar does not change \(\Delta_P\).

For a concrete correlated model with native retained band AP signs, let \(K=\left(\begin{smallmatrix}p&1-p\\1-p&p\end{smallmatrix}\right)\) with fixed \(1/2<p<1\), and \(a_\pm=\exp(x\pm d_0/\beta)\), \(d_0\ne0\) fixed. The exact Perron root is
\[
 r_\ell=e^{\ell x}\left[p\cosh(\ell d_0/\beta)+
            \sqrt{(1-p)^2+p^2\sinh^2(\ell d_0/\beta)}\right],
\]
so \(\Delta_P=\frac{p}{1-p}d_0^2\beta^{-2}+O(\beta^{-4})\). This genuinely correlates adjacent local-clock variables and still screens every physically separated band current regardless of deterministic centering. It is a two-state effective-card diagnostic, *not* an identification of the SU(2) fine compact measure with a finite-state transfer or a replacement of either physical history. For positive symmetric compact kernels the same bound can be stated with finite relative Hilbert–Schmidt trace factors, using \(\|T_i^n\|_2\le r_i^{n-1}\|T_i\|_2\); their logarithms must be proved smaller than \(N\Delta_P\). For the native signed complementary weight, no such positive Perron estimate has yet been proved. Neither a positive curvature gap nor the iid mechanism is asserted for the actual tuned history.

Net result: the local Haar/angular averaging proposal has a falsifiable exact failure mechanism which survives positive correlations and preserves the two AP charge factors and signed source contact. The actual complementary Pfaffian can in principle change the five mixed/diagonal moments; controlling it on the same physical mass, gauge and wave history remains the hard gate. No score credit.


## 5. A local conditional variance test, and the precise self-averaging threshold

The positive-profile pressure obstruction has a local criterion that does not require iid clocks. Consider an exact positive nearest-neighbor local profile reference on an even cycle, with \(a_j=a(X_j)>0\) a site variable and \(S_N=\sum_j\log a_j\). For \(0\le\ell\le2\) let the *entire same-cycle* tilted law have density proportional to \(e^{\ell S_N}\) with respect to that reference. Suppose at a nonadjacent set of at least \(cN\) sites, conditioned on the **shared** exterior, two single-site windows of \(\beta\log a_j\) are separated by \(d_0>0\) and each receives probability at least \(\eta>0\), uniformly in \(\ell\) and almost every exterior. Such a statement, in a positive local reference made from only a fixed number of Wilson terms per marked angle, would for example follow from uniform boundedness of the actual local Boltzmann log oscillation on two thermal windows of bounded scaled angular volume. It is not implied by locality of the original action after a complementary Pfaffian is integrated out.

The conditional law on this selected set is a product **because it is the exact assumed nearest-neighbor local profile reference at fixed common exterior**. By conditional variance, each tested site contributes \(\ge\eta^2 d_0^2/\beta^2\), and there are no conditional cross covariances. Thus
\[
 \frac{d^2}{d\ell^2}\log Z_\ell=\mathrm{Var}_{\ell}(S_N)\ge c'\,N/\beta^2,\qquad
 \log Z_2-2\log Z_1+\log Z_0
 =\int_0^1\!\int_s^{s+1}\mathrm{Var}_\ell(S_N)\,d\ell\,ds
 \ge c' N/\beta^2.
\tag{10}
\]
The same cutoff-specific pressure result follows for a positive PF model where the normalized log traces converge with increasing cycle length at each fixed \(\beta\). So a local genuine Markov dependence does not suppress the pressure curvature merely by supplying sign symmetries or fixed finite correlation. A full time-history Ward argument would need a true self-averaging or cancellation of the retained mass substantially stronger than these local fluctuations. Equation (10) is not a positivity assertion about the actual signed \(p_\perp\); strong global correlations or signed source weighting can escape it.

For an explicit scale at which averaging **can** recover order one, keep the same double AP factors in a diagnostic where the retained scalar on a time level is \(a=1+m+M^{-1}\sum_{r=1}^M w_r\), with \(w_r=2(1-q_{0,r}^2)\) and independent local thermal angular modes of section 2. This ingredient could be understood as genuinely independent exclusive **Wilson reference** links at fixed all other links if no chosen links share a plaquette and their staples agree; it is not independence under the interacting complementary Majorana measure or a derivation that the actual retained mass is such an average. Let \(\varsigma_\beta^2=\mathrm{Var}(w_r)\sim24/(\kappa^2\beta^2)\). Matching the only relevant two-sector pressure tie \(\mathbb E a^2=1\) can here be done by the deterministic \(m=\sqrt{1-\varsigma_\beta^2/M}-1-\mathbb Ew_r\) within the negative logarithmic mass tube. Then
\[
 \Delta=-\log(1-\varsigma_\beta^2/M)\sim 24/(\kappa^2 M\beta^2).
\]
If \(n_2/N\to q\in(0,1)\) and \(N\Delta\to\lambda<\infty\), exact (3) gives
\[
 C\longrightarrow\frac{e^{-q\lambda/2}+e^{-(1-q)\lambda/2}}{2+2e^{-\lambda/2}}>0 .
\tag{11}
\]
Thus \(M\gg N/\beta^2\) gives \(1/2\), \(M\asymp N/\beta^2\) leaves an order-one reduction, and \(M\ll N/\beta^2\) forces vanishing even at the optimal scalar match. This exact averaging threshold is for the physically counted band diagnostic; it states a concrete target for the actual spatial coarse source/mass map, not a computed effective mass law.

Finally on the nonflat homogeneous profile the spatial \(12\)-plaquette invariant \(2-\operatorname{Tr}U_{12}=(1-\cos\theta_t)^2\) (direct quaternion product) distinguishes all nonnegative deficits \(w_t=1-\cos\theta_t\). Any actual local conjugation, color reflection, center transformation of adjoint fields, or plaquette orientation reversal preserves the corresponding adjoint invariant on the near-identity branch, and hence cannot implement \(a_t\mapsto a_t^{-1}\) there unless \(a_t=1\). The positive symmetric two-state reference in section 4 does have a perfect global log-sign flip at \(x=0\) before vacuum tilting, yet still exhibits (7)'s curvature suppression. If the actual signed source could be compared to a positive diagnostic with an upper raw moment factor \(R_N\) and a lower same-normalizer factor \(r_N\), its bound would be \( (R_N/r_N)C_{\rm reference}\). A nonzero polynomially normalized current with reference curvature \(\asymp\beta^{-2}\) would require an exponential change of order \(e^{cN/\beta^2}\) in that comparison, or avoidance of the positive-profile premise itself. This is the explicit normalization target; no signed comparison of this quality is proved.

Standalone exact verify_X3_native_two_charge_pressure_drift.py returned exit 0 with 280 assertions for literal AP determinants, both oriented Pfaffian factors, the raw one-pair current contact, compensated moment bounds, and doubly marked same-history correlated cycles. Thermal Gamma/variance and occupation statements are analytic and do not follow from those finite fixtures.

At the optimal two-pressure tie \(y=0\), the same local iid law's balanced profile event is exponentially rare under the correct band vacuum even without a CLT: \(\mathbb P_{\rm ref}(|S_N|\le2L)\le e^{2L}\mathbb E e^{S_N}=e^{2L-N\Delta/2}\), while \((1+e^{S_N})^2\) is bounded on the event and the full denominator is at least 2. In this case the vacuum is an exact mixture of sectors 0 and 2 with equal weights tending to 1/2; the intermediate sector 1 has total weight \(2e^{-N\Delta/2}/(2+2e^{-N\Delta/2})\). The odd pin uses across-arc changes of sector, so symmetry between the two vacuum phases is not an order-one current witness. These sector weights are fully normalized within the diagnostic; the true physical complementary measure still requires separate control.


### Improved odd source smearing cannot evade the positive two-mode diagnostic

For each fixed scalar profile the two paired band factors have the equivalent actual ordered AP band Fock trace of the four occupation states \(\alpha\) with \(k_\alpha=0,1,1,2\) and nonnegative step weights \(a_t^{k_\alpha}\). This representation gives the same \((1+A)^2\) partition and the literal one-pair ordered CAR sources (1); it is the band diagnostic only, not a further factorization of the physical complementary Fock/gauge history. For any *band odd* matrix \(O\) and its adjoint at the other source slot, the resulting nonnegative weight is a sum over opposite parity states of
\[
 |O_{\alpha\beta}|^2\,e^{k_\alpha D_1+k_\beta D_2}.
\]
For distinct bounded source matrices the analogous absolute estimate uses the product of their entrywise bounds. One of the charges must be 1 and the other either 0 or 2. Therefore in the iid and positive transfer diagnostics the only possible mixed pressures are \((0,1),(1,0),(1,2),(2,1)\). All have exactly the upper bound (4), with the corresponding arc swap when needed, since \(n_1,n_2\) are both macroscopic. Multiplying by the finite count of odd matrix entries and their squared bound leaves the same exponential screening for any polynomially bounded gauge/profile-dependent odd band source, even an adapted spin test or a finite number of coincident CAR insertions already assembled into that odd matrix. A finite-width time stencil can at most insert bounded factors on finitely many selected steps and does not change the two arc pressures. This blocks overcoming the **diagnostic** by choosing a more favorable bounded odd band smearing; an original source involving complementary modes requires its actual mixed full-history moments and is not covered by the diagnostic.
