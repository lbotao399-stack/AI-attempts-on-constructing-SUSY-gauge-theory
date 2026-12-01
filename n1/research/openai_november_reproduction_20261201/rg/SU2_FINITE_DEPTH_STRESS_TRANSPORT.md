# Finite-depth two-stress transport on the unchanged original-path stem

This extends the checked one-shell statement in su2_two_stress_fast_shell_matching.md to a *fixed finite depth* on the literal #157 original-path fermion stem (dcca26f87e9dd50114da3be53f0aa06591ec14cc, 01/composed_kernel_and_gap.md, §§1–5). It uses the exact tagged October gauge kernels at those same stages, not a new bare action at each stage. The positive statement concerns a terminal conditional body; the terminal signed integration and an alternative choice of fermion paths are kept distinct.

## 1. Exact finite history and normalized joint body

Fix depth \(h\), admissible odd finite gauge blocking ratios \(L_i\), and all finite predictor patches/convolution parameters. For the explicit #157 bare gap use the allowed composed ratio \(L=3^d=\prod_i L_i\) with its specified ordered original-fine-link paths. Keep all geometry fixed as the periods grow. Gauge variables are \(U_0,\ldots,U_h\), with \(U_h=V\) the fixed output and input Wilson coupling \(\beta_0\). Every original kernel \(K_i(U_i,U_{i+1})\) has its actual incoming noise multiplier; require the ratios \(\beta_i\lambda_i/\beta_0\) in a fixed compact subinterval of \((0,\infty)\) at this finite depth. Retain each conditional tag likelihood and normalized link factor. Compatibility of local gauge actions means the gauge values at the roots of each finer nested cell are exactly the values used on its coarse image. The standard nested forest is taken within each step's cells and must lift its root changes constantly along each prior fixed forest. This is possible for the literal nested centered cells when the periods are divisible by \(L\). Periodic gauge changes preserve the AP spin seam.

First collapse **all the prescribed fermion contacts**, not their intermediate signed effective actions. The mean is \(B_L(U_0)=L^{-1/2}Q_L(U_0)\), and the full contact \(c_L(U_0)\) is the site-diagonal **color matrix** of #157 Eq.(4); the scalar \((1-L^{-1})/2\) is valid at flat links, not on general histories. Every path used in that composition is expanded as the prescribed ordered word in the **original** fine \(U_0\). The intermediate Majorana integrations commute polynomially with every gauge integration, with all original source factors still present. For bounded Dirac shear stencils \(J_1,J_2\) on disjoint fine supports, the joint terminal conditional scalar is exactly
\[
 {\cal Z}_{h,F}(s;V)=\int\Bigl[\prod_{i=0}^{h-1}dU_iK_i(U_i,U_{i+1})\Bigr]
 e^{-\beta_0 S_W(U_0)}
 \det(c_L)^{1/2}\frac{\operatorname{Pf}(C_0 M_h(s))}{\operatorname{Pf}(C_0)},
 \quad
 M_h(s)=D_W+B_L^*c_L^{-1}B_L+s_1J_1+s_2J_2 .
\]
The stars in real coordinates have the charge-compatible reverse/transpose continuation. Assume the supports have uniformly bounded row/column sums for normalized \(J_i\), including the overlap count (one may factor out physical engineering/polynomial weights before applying the bound). Use the original #157 compact mass cap \(|m|\le\gamma_d=1/[8d L^4(L-1)]\), guaranteeing \(\Re M_h(0)\succeq\gamma_d I\) along every joint real gauge history. The all-history holomorphic tube is the explicit original-fine-link tube. Thus the displayed scalar is positive at \(s=0\); at no point is a signed intermediate output divided by its partition, nor a later generated Dirac operator replaced by fresh Wilson. All original input interactions evolved from the Wilson action are contained in this joint integral rather than omitted.

## 2. The finite-depth rooted ellipticity estimate

Fix the terminal root gauges to identity. Gauge fixing time-independently is not required: use finite periodic gauge transformations with the spin seam left as a separate sign. Proceed from layer \(h-1\) downward, setting its forest to 1 with root values fixed by the already chosen coarser gauges. Lifting an upper root change constantly to the corresponding lower cell preserves its already fixed tree edges. Local Haar edge swaps, iterated with Fubini, give product Haar in the nonforest variables; all kernels and the original-path fermion body are invariant under this compatible gauge action. There is no independent unfixed gauge rotation of one intermediate layer.

The flat unweighted Hessian in these joint rooted variables has the form
\[
 E_2=\frac12\|d a_0\|^2+
       \frac12\sum_{i<h}\kappa_i\|a_{i+1}-P_i a_i\|^2,\qquad a_h=0 ,
\]
with positive \(\kappa_i\) in fixed compact bounds and with the actual frame/connector differential \(P_i\). The only two estimates needed from the one-stage audited word-fill are
\[
 \|d P_i a_i\|\le C_i\|d a_i\|,
 \qquad
 \|a_i\|_{\rm rooted}\le C_i (\|d a_i\|+\|P_i a_i\|).
\]
For the first, compare the actual predictor to the exact straight rooted transport; their difference uses only fine faces, and the coarse curl of the straight transport is the sum of the fine faces in its spanning strip. For the second, every internal edge in forest coordinates is a fixed return loop, and a crossing edge differs from the corresponding straight root transport by a fixed return loop. The one-shell relative word-fill argument applies even for a box wrapping periodically by doing its word lift first. Sum squared local estimates using the fixed patch incidence. Forward induction controls \(d a_{i+1}\) by \(d a_i\) and the mismatch; backward induction from \(a_h=0\) now controls all \(a_i\). Consequently \(E_2\ge c_h\sum_i\|a_i\|^2\) uniformly in the growing periods. Its Hessian has fixed range and a uniform upper norm on the final-cell graph; constants may and do depend on the *whole finite geometry*.

The needed all-tag relative estimate has the same forward/backward proof. For a reference \(v\) near identity on all layers and real variations \(w=u-v\), write \(\Delta F_i\) for the relative plaquette matrices, and \(\Delta D_i\) for the relative connector defects \(U_{i+1}P_i^{\rm tag}(U_i)^{-1}\) minus their reference values (with the appropriate Lie coordinate difference after trivialization). The literal one-step relative word fill implies
\[
 \begin{split}
 \|\Delta F_{i+1}\|&\le C_i\bigl(\|\Delta F_i\|+\|\Delta D_i\|
                                  +\eta\|w\|\bigr),\\
 \|w_i\|&\le C_i\bigl(\|\Delta F_i\|+\|\Delta D_i\|+
                              \|w_{i+1}\|+\eta\|w\|\bigr),
 \end{split}
\]
where \(\eta\) bounds the reference link/defect distance from identity. To obtain the first, replace each link of the coarse plaquette by its defect times the predicted link, substitute straight transports using the all-tag relative \(P_i-T_i\) estimate, and express the straight plaquette in conjugated fine faces. Terms differentiating these conjugators carry a reference face-minus-identity factor \(O(\eta)\). The second uses the internal and crossing return loops as above and substitutes \(U_{i+1}=D_iP_i\). On the complementary rough patch the same all-tag relative estimate compares to the one smooth reference value; no rough branch is analytically continued. Iterating the two inequalities gives \(\|w\|\le C_h(\|\Delta F_0\|+\sum_i\|\Delta D_i\|)+C_h\eta\|w\|\). For small \(\eta\) absorb the last term. This controls variations on every zero-extended subset as well (the other coordinates have \(w=0\)). At final \(V=1\) take \(v=0\). For terminal \(V\) in a fixed sup-small rooted chart \(\sup_e d(V_e,1)<\epsilon_h\), solve the common smooth stationary equation by the finite-range Hessian inverse and the uniform-row implicit contraction; the small radius depends on the whole finite geometry, not the volume. At the reference every tag is on the common analytic branch, and all first-order energy terms cancel by stationarity. The one-shell exact square/linear remainder identity, summed over joint faces and mismatches, now proves the real tagwise displacement bounds \(c'_h\|w\|^2\le E(u)-E(v)\le C'_h\|w\|^2\). The extra quadratic remainder is \(O_h(\eta\|w\|^2)\), paid by shrinking \(\epsilon_h\). This establishes the reference geometry needed for recentering; it is not an assumption that the physically generated terminal field lies in this chart with high signed probability.

## 3. Two separated shear marks, including retained descendants

Use the already checked #186-style one-copy comparison on the joint final-cell graph: each final cell has a fixed finite number of layer coordinates, term ranges/incidences are fixed, and all smooth-branch tag averages still have normalized total weight one. Finite-degree whitening of the joint positive Hessian with \(K_h=\lceil C_h(1+\log(1/g))\rceil,\ g=\beta_0^{-1/2}\), gives range \(O_h(K_h)\), exponentially small covariance error and the same rough-block suppression as the single shell. In particular a rough block pays \(\exp[-c_h R^2 k+C_h K_h^4k]\) for \(k\) bad centers, by the real relative displacement bound above with the original tagwise weights and \(R^2\asymp_h K_h^4+|\log g|\). The fixed color contact and all gapped fast inverse atoms have uniform rooted exponential supports by #157; loss of powers in \(K_h\) from the finitely many extra layer degrees changes only constants. Keep compact rough tag sums undivided, as in the one-shell proof.

The deterministic scalar fast mixed Hessian at \(v\) is again \(-\tfrac12\operatorname{Tr}(G_hJ_1G_hJ_2)\), localized in the two original source supports. Every remaining connected cluster in the normalized conditional log contains both marked roots. Reserving the same spare exponent \(b_K\asymp(1+K_h)^{-4}\) and paying the effective support range gives, uniformly over the terminal chart and fixed geometry,
\[
 \big|\partial_{12}\log{\cal Z}_{h,F}(0;V)\big|
 \le C_h R_1R_2(1+K_h)^{b_h}\,
             e^{-c_hD/(1+K_h)^5},
 \qquad D=d_{\rm final}(S_1,S_2).
 \tag{1}
\]
The rooted proof is unchanged at \(h=1\) (checked initial case). This rate at fixed \(h\) is superpolynomially small for physically separated fixed-volume smearing supports and \(\beta_0=4\log N\). It gives no constants uniform under a changing/growing blocking geometry.

For retained descendants do **not** equate this scalar Hessian to the entire marked source. The exact conditional retained polynomial before gauge averaging contains
\[
 D'_h=c_L^{-1}-c_L^{-1} B_L G_h B_L^*c_L^{-1},\qquad
 G_h=M_h^{-1},
\]
and the same mixed-original-source and direct-source terms of #157 (13). Its first and second shear derivatives use the exact \(G_i=-G_hJ_iG_h\) and \(G_{12}=G_hJ_1G_hJ_2G_h+G_hJ_2G_hJ_1G_h\). Thus single stress column atoms have exponential endpoint tails measured from their own source root; the direct double derivative has a chain joining both supports. The same replacement rules apply to every fixed-degree original mixed source row, with its charge signs. After gauge averaging, for any **fixed retained degree** \(2k\), insert the \(k\) labeled retained bilinears (or the equivalent labeled degree-two source counters) before taking the normalized log. The deterministic Gaussian at \(v\) is factored out; each marked product connecting both shears must still contain a connected cluster visiting both original roots. The spare rooted exponent pays its diameter exactly as in (1), with constants and polynomial powers allowed to depend on \(k\) and the fixed marked roots. Single-stress descendants and products of two such descendants are not bounded by (1); these are the surviving coupled Majorana stress columns. The bound at each fixed \(k\) does not permit summing every retained degree up to \(12V_h\) through a signed terminal integral.

## 4. Signed terminal scalar contribution with an authentic output cutoff

Let \(f(V)=\partial_{12}\log{\cal Z}_{h,F}(0;V)\) multiplied by any bounded cutoff of modulus at most one supported in the stated terminal chart. In full differentiation the no-retained-field coefficient \(f\) multiplies the entire exact unmarked retained polynomial; integrating its terminal Grassmann variables then restores the original signed Pfaffian with the original conditional gauge chain. On integrating \(V\), let
\[
 \Xi_N=\frac{\int e^{-\beta_0 S_W(U_0)}
                      |\operatorname{Pf}(C_0D_W)/\operatorname{Pf}(C_0)|\,dU_0}
                 {|Z_N|}
\]
with the original signed thermal denominator \(Z_N\). Since the full \(K_i\)'s have normalized nonnegative kernels, the magnitude of the actual terminal \(f\) insertion divided by \(|Z_N|\) is bounded by \(\Xi_N\sup |f|\), with no product of intermediate phase norms. This is one exact truncated signed-scalar bound, not replacement of the physical normalizer by a conditional body. Positivity gives \(\Xi_N=1\) for \(m\ge0\). In a negative tube, the existing adaptive spectral lift bound \(\log\Xi_N\le C(N|m|+N^4|m|^{5/2})\) would pay this *cutoff scalar* if \(|m|=o(N^{-6/5}(1+\log\log N)^{-2})\) at fixed geometry. At pole-scale \(m\asymp-1/\log N\) this published bound is much larger than the separation exponent in (1), so it cannot force the result. The discarded terminal cutoff region and actual shifted retained/current normalization remain separate. An all-field localized soft lift cannot fix this merely by requiring \(V\) in the good chart: \(U_0=\cdots=U_h=1\) belongs to that chart and has the genuine AP spatially constant plane wave at \(p=\pi/N\). Its original real Wilson quadratic pairing is \(-a+1-\cos p\), \(a=-m\). For the local spectral lift \(2(a-W_s)_+^{1/2}{\bf1}_{B_s}(a-W_s)_+^{1/2}\) its half-lift pairing is exactly \(a\sum_s|B_s|/N^4\), since \(W_s\) is zero on that spatial mode. Hence even on this good history the fieldwise sign gate \(\Re D_m\succeq-V_{\rm loc}/2\) would require \(\sum_s|B_s|/N^4\ge1-(1-\cos p)/a=1-O(\log N/N^2)\) at pole scale. A small supported two-mark tube cannot supply that all-field comparison. This is a limitation of the proposed sign-lift gate, not evidence that the flat Pfaffian itself is negative or that the integrated stress matching fails. In a growing-depth continuation a necessary invoice for this particular absolute estimate is that \(c_h D/(1+K_h)^5\) exceed \(\log\Xi_N\) plus the log of all geometry and engineering factors; this is not an established Calendar budget.

## 5. Exact failure if paths are secretly rebuilt from independent intermediate fields

The proof does not work on a modified joint stem \(Q_2(U_1)Q_1(U_0)\) with the second paths computed in the independently sampled intermediate links rather than the prescribed #157 original-edge words. There is a literal compact obstruction even at two ratio-three levels. Set \(U_0=1\); take \(U_1\) pure gauge with its vertex rotations depending only on the first spatial residue in each centered three-cell. Assign rotations \(0,2\pi/3,4\pi/3\) about one color axis to the three residue classes, with central root identity (each class has 27 sites). The AP soft plane wave on the fine lattice has zero spatial momentum, temporal \(p=\pi/N\), and its color vector lies in the orthogonal color plane. \(Q_1(1)\) sends it to the corresponding AP coarse plane wave. For \(Q_2(U_1)\) every path gives the root-to-end gauge rotation with its common AP seam; temporal phases are constant across each spatial triplet. The sum of the three adjoint rotations on that color plane is exactly zero. Therefore the composed mean annihilates that original fine AP mode. The original point on the compact joint support is admitted by strictly positive noise weights (with intermediate mismatch); it is not a common zero-action saddle. On this mode the augmented \(M_h\) is simply \(D_W\), with real part \(m+1-\cos(\pi/N)\) and at \(m=0\) singular value \(2\sin(\pi/(2N))\). Thus no all-history positive accretive tube uniform in volume exists for that changed composition, and on pole-scale negative \(m\) its Hermitian part is negative there. One would need a genuinely different bad-history/cofactor argument, not reuse of the #157 original-path uniform compact gap.

No original two-pairing terminal estimate or score change is claimed.
