# Literal November forward first jet and the original guarded raw gauge-square read

This supplements (without changing) the independently reviewed original nonflat conditional clover-square gauge integration note. Here we discharge the fine radial first-jet binding for that specific raw terminal gauge-only observation. We also treat its actual finite stencil good indicator. It is a forward conditional-observation map, not the full inverse of the source-restoration column.

## 1. The exact original forward predictor, not a model stationary inverse

Primary source: November manuscript continuum-yang-mills-theory.pdf, repository yang-mills-group/OpenAI-informal-20261115, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, blob 693327be07b624cd7c98344da10f6c6bab533fbb. Checked the local text of printed pp.36–38 (§7.1) and pp.70–73 (§8.7.2), including displayed (8.35) and immediately following flat predictor derivative. The primary source is explicit about forward versus inverse stationary operators.

In §7.1 the fine lattice coordinate is x, coarse root Ly, positive coarse bond (y,y+e_i). The smoothing law w is the J-fold convolution of the centered uniform L-box. The frame objective for patch D_y is the normalized all-pair sum of s(h_x U(gamma^pi_{xx'}) h_{x'}^{-1}) over uniformly averaged coordinate path orders, with root h_{Ly}=1. The strict small pair loop tests select its minimizing branch. The bond samples are h_{y,x} U(x→x+L e_i) h^{-1}_{y+e_i,x+Le_i}, averaged in the group with the law w(x−Ly). On the analytic minimizing branch each frame/bond predictor is deterministic, ignores the corresponding reference tag, and has exact likelihood one. The original normalized bond innovation is then the product central law used in the preceding note; repair/other unused tags still have probability one when the canonical terminal bra is taken.

The original §8.7.2 proves uniqueness and analyticity of both minimizers on an open real flat neighborhood, quantitatively containing max logarithmic fine link size ≤ ε_J/L. Equation (8.35) derives the linear frame differential in uniformly mean-zero coordinates:
\[
 \dot h^{\rm unif}_{y,x}(a)
 =-|D_y|^{-1}\sum_{u\in D_y}\operatorname{av}_{\pi} I_{xu}^{\pi}(a),
\]
where I is the signed path integral of the fine one-form a. Subtract its weighted mean to obtain weighted-centered \(\dot h^{\rm wt}\). On each bond the weighted-centered endpoint contributions cancel separately since the sample uses the same centered w on both translated patches. The weighted group mean differentiates at identity as the weighted Lie-algebra average. The literal rooted derivative proved immediately after (8.35) is therefore
\[
 Q_r a=Q_1a+d'_0\psi(a),\qquad
 (Q_1a)_{y,i}=\sum_x w(x-Ly)\sum_{l=0}^{L-1} a_i(x+l e_i),
 \quad \psi_y(a)=\dot h^{\rm wt}_{y,Ly}(a).
\]
This exact forward identity is in the primary PDF itself. It is not the hypothesized identification of the **inverse fine stationary minimizer** in GaugeRows overlap_gauge_rows_dec25.md blob dfb7646472768599e21d88fb0d9a6865e7f97a21 §6. In particular no inverse-predictor or nonlinear curved-history identification is needed for this single forward raw observation.

## 2. Literal fine radial test and all 24 predictor loop derivatives

Use actual Fields overlap_fields_all_dimensions_dec25.md blob 62a24320746e84e9a011578754baed6f9886bbbd §1(1),(3) and Step overlap_composite_step_dec25.md blob 00e1f47fca40616f1b903db9a731aa1e24dd7e00 §2. The scalar curvature test at a fine root o is the link exponential of \(\epsilon t_{s+1}\) times the unit-edge integral of \(A_B(x)_i=(x-o)^\rho B_{\rho i}/2\) in one fixed color (polarize color invariance as in the original read). On all the finite path stencils in §7.1 take the covering-lattice lift about the root. The original local Taylor test is not a globally periodic affine test; the primary finite argument works on the lift, and the period is large enough to include these local windows. Extend smoothly/periodically outside that finite window if needed; only the actual finite predictor stencil is used.

For this affine A the link integral equals the value at the starting point, because \(B_{ii}=0\). Thus
\[
 (Q_1 A_B)_{y,i}
 =\frac{L}{2}\sum_x w(x-Ly)(x-o)^\rho B_{\rho i}
 =\frac{L^2}{2}(y-o/L)^\rho B_{\rho i}
\]
by the exact mean of the centered convolution. The gradient correction has exactly zero loop sum. On an oriented elementary coarse leaf in plane i,j with quadrant signs σ,σ', its literal actual rooted predictor differential has signed circulation
\[
 \frac d{d\epsilon}\Big|_0 Q_p(V(\epsilon;B))
      =\sigma\sigma' L^2 t_{s+1} B_{ij}.
\]
This holds for every one of the 24 based predictor loops in the clover and for any actual allowed local tree choice, since the predictor branch is already deterministic and gauge gradients do not change the linear curl. If one uses the root-centered frame itself in the affine calculation, the order average of path integrals between x,u is the straight integral \(x^\rho B_{\rho i}u^i/2\) after translating o to zero, because reverse orders average the antisymmetric path areas; (8.35) then gives its root-normalized straight radial frame. The preceding direct Q_r identity is enough and avoids needing any additional frame formula.

The original color convention of Insertions overlap_division_insertions_dec24.md blob 580320f6fd4bbbce6466c0472710532b7ed59b82 §1 has \(T_i=-i\sigma_i/2\), with the same color contraction in all gauge-square components. A unit quaternion generator e_i corresponds to 2T_i. The preceding noise moment formulas in quaternion vector coordinates convert every first jet and every output F by this same factor; the quadratic read relative to the **original** two-clover stencil therefore has exactly the coefficients r0,r1,r2, not an additional 4. Indeed a predictor log B_i T_i has vector B_i e_i/2, and extracting original color coordinate multiplies by 2 at both ends.

## 3. Exact unguarded normalized forward quadratic map

At the coarse root use the literal original gauge-only stencil \(G_{pq}=t_s^{-2}F_p\cdot F_q\) (Step §1(1)). Denote the normalized conditional noise-observation map, applied to scalar A(U), by
\[
 {\sf K}^{\rm obs}_{s+1,s}A(V)
   = \int A(U)\, d\mu_{\beta_{s+1}\kappa}^{\rm bonds}(U\mid Q_r(V)),
\]
with the actual predictor/choice law as in §7.1. Under canonical terminal bra this is exact also with any complete already-formed fine source ket by Integrand overlap_occupied_integrand_dec24.md blob 2d7533f6e81eb64d8a9b608248764072445d4367 §1. It is not the conditioned reverse map for an insertion on the finer integrated history.

The scalar reading of \({\sf K}^{\rm obs}_{s+1,s} G_{pq}\) on the fine radial test, after value-at-identity extraction, is exactly multiplication by
\[
 {\cal E}_s=L^4(t_{s+1}/t_s)^2
\]
times r0 if p=q, r1 if distinct planes share one axis, and r2 if complementary. This follows by substituting the exact first jets from §2 into the sign-weighted quadratic forms of the preceding note. The second derivative of Q_r does not enter since the complete gauge scalar has zero first differential at flat links. The normalization \({\cal E}_s\) is the engineering of a **coarse observable tested on fine curvature**, hence grows like L^4 and is deliberately opposite to the per-child \(L^{-4}\) of Step §4(3). It is not a correction yet to the latter source RG matrix. For a smeared profile the original physical lattice quadratures and root sums must still be carried; this is at one specified root and literal constant-profile radial read.

In the original full exclusive E_L⊕E_R/T2 gauge-square isotypic block, the conditional raw top map after dividing by this engineering factor is
\[
 M_E=\frac12\begin{pmatrix}r_0+r_2&r_0-r_2\\r_0-r_2&r_0+r_2\end{pmatrix},
 \qquad M_{T_2}=r_1 I.
\]
The coefficient r_j uses the actual \(\tau=\beta_{s+1}\kappa_{\rm noise}\) and no independent fitted input. All are strictly positive for τ>0. The positive E mirror coefficient is \((r_0-r_2)/2=3/(4\tau)+O(\tau^{-2})\) as τ→∞. The exact raw conditional inverse norm before the engineering scalar is m^-8. This is now an actual fine-radial first-jet result for the original **unmasked** terminal gauge-only probe, not just a predictor-coordinate calculation.

## 4. The literal output good indicator has an all-power-small top-read effect in this forward scalar component

Insertions §2 puts the good test on a stencil and its incident faces; Step §1 says at levels below the bare one the gauge-square stencils carry their path good indicators. Startup overlap_occupied_startup_dec24.md blob 71c4234fcddd2237c65bbe7ace0651e1700e4e4d §1 defines the flags as sites incident on a plaquette with chord >t. Common Step overlap_schedule_step_dec26.md blob 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 §1 fixes \(t_s=x_s^{-1/2}S_s,\ S_s=\exp((\log\log x_s)^2)\) and actual neighboring x. For the original **output gauge-only raw stencil** these good tests depend solely on the original coarse links in the path/incident-face set. This set of plaquettes and their bond union is finite, of bounded size in coarse native units, and can be different for different components. Freeze it separately for every actual component; do not replace the mask by a common smaller support in a physical fit. This guard does not include arbitrary later mixed source, discrepancy tests (which involve fine and coarse links), packing ownership, or output reference-stationary pair predicates.

Let \(\chi(U)\) be this literal good indicator on the specified output stencil, let B be the finite union of all positive bonds read by its plaquettes and F. All bonds outside B integrate to one when the immediate canonical bra is taken. The difference of guarded and unguarded source is exactly
\[
 H(Q)=E_{\mu_\tau(U\mid Q)}[(1-\chi(U))\,F_p(U)\cdot F_q(U)]/t_s^2 .
\]
Its Q derivatives are obtained by differentiating the density in the original U variables, so **no derivative of a flag** is taken. The mask, thresholds and plaquette paths remain fixed by the original program. The function of Q is smooth on the finite product group (the original density is smooth globally), and differentiation under the finite integral is elementary. At Q=identity the bad event implies some bond in B has chord ≥ t_s/4 (if all smaller then every tested plaquette chord ≤t_s). Thus
\[
 {\mathbb P}_{I}(1-\chi)\le |B| Z_\tau^{-1}e^{-\tau t_s^2/32}.
\]
A useful elementary lower bound for τ≥1 is \(Z_\tau\ge c_0\tau^{-3/2}\), \(c_0=8e^{-1/2}/(3\pi^3)\). Restrict Haar to its chord ball radius τ^-1/2 where price ≤1/(2τ); its angular radius θ=2asin(τ^-1/2/2) obeys θ≥τ^-1/2 and θ≤π/3. Haar radial ball mass \(\pi^{-1}\int_0^\theta 2\sin^2u\,du\ge8\theta^3/(3\pi^3)\).

For a logarithmic predictor test \(Q_b(\epsilon)=\exp(\epsilon A_b)\) the density relative to Haar is \(P_\epsilon\). Since \(|s'(U_bQ_b^{-1})|\le |A_b|\), \(|s''|\le|A_b|^2\), differentiating the complete product likelihood gives exactly
\[
 |P_0''|\le P_0\left\{\tau\sum_{b\in B}|A_b|^2+\tau^2\big(\sum_{b\in B}|A_b|\big)^2\right\}.
\]
The normalization Z does not vary with Q. The first derivative of H at Q=identity vanishes by global constant-color invariance; the exact guard and raw F dot carry that invariance, so no invariant linear functional of the adjoint predictor tangent exists. Thus the complete first chain derivative Q_r of the actual fine radial test suffices also for its second derivative; no Q_r second derivative remains. H moreover is covariant under simultaneous independent site gauge action on predictor Q and U (central law and fixed curvature chord tests); at Q=identity its Hessian kills a lattice gradient by differentiating this invariance and using the vanishing gradient. Consequently replace the actual gradient component \(d'_0\psi\) by zero for this read only, using the literal affine tangent from §2.

On this fixed coarse stencil the logarithmic tangent of unit B is bounded in the original quaternion norm by \(C_{B} L^2t_{s+1}\); here \(C_B\) is a fixed geometry constant, independent of τ and L, after anchoring the radial test at the same coarse root (fine root offset can be removed by a gradient). Also \(|F_p\cdot F_q|\le C_{\rm color}\) uniformly, with the literal color basis fixed. It follows after the factor demanded by actual Fields/Step reading, i.e. coefficient of ε² = half the second derivative,
\[
 \frac{|P_{FF}^{\rm fine} {\sf K}^{obs}[(1-\chi)G_{pq}]|}{{\cal E}_s}
 \le C_{\rm stencil}(\tau+\tau^2)\tau^{3/2}
                 e^{-\tau t_s^2/32}.                            \tag{A}
\]
Here \(t_s^{-2}\) is already included in G. The same bound applies to the finitely many polarized read matrix entries; take fixed finite matrix norm factors for the full 10-dimensional block. This uses actual output guard, not an auxiliary smooth cutoff. The value-at-identity extraction only changes an explicit scalar and has no effect on (A). For the highest full signed gauge stencil the flat identity sum cancels by the original finite symmetry when actual masks are symmetrically retained, but no identity cancellation is needed to bound its quadratic error.

With the actual Common scale band \(\beta_{s+1}\asymp x_{s+1}\), fixed positive noise κ, \(x_{s+1}/x_s\to1\) by Step §1(3),(4), the prefactor grows at most as a fixed power of x_s, while \(\tau t_s^2\ge c S_s^2\). Thus (A) is smaller than every fixed inverse power of x_s on this history. In particular the exact sign of the raw E mirror entry after this literal output stencil good mask remains positive for sufficiently weak stages:
\[
 {\cal E}_s^{-1} ({\sf K}^{obs}_{s+1,s})_{E_L\to E_R}
       = \frac{3}{4\beta_{s+1}\kappa_{\rm noise}}
                    +O(\beta_{s+1}^{-2})+O(\tau^{7/2}e^{-cS_s^2}).
\]
This denotes the diagonal copy-to-copy E coefficient (equivariant same-stencil symmetry). Even if one keeps a fixed individual basis of the complete matrix rather than the symmetrized E row, the norm bound (A) gives this assertion for the corresponding numerical matrix entry with its original signs. The inverse of this forward raw block divided by engineering also has certified norm ≤\(m^{-8}/(1-m^{-8}\|{\rm error}\|)\) once the product <1. For each finite fixed actual τ and t_s the explicit tail bound, rather than a claim of arbitrary sign, is available. If a source stencil carries any extra mixed fine/coarse guard, likelihood or terminal reference contraction beyond the one described here, this result does not pay it. Those are separate actual source terms.

## 5. Why this does not close the original reverse Columns fit

The real marked renormalization maps in Columns overlap_schedule_columns_dec26.md blob 0af3494e8e99bbc22130965f8848da43fbe0af50 are computed at fixed coarse argument by integrating the actual **fine marked density and fitted correction**, then aligning short roots before extraction and restoring the complete long, scalar, lower profile and packing entries. This differs from the forward observation map \({\sf K}^{obs}\) above. Adjointness holds only after coupling to the actual unconditioned fine density and integrating the coarse argument, with the full bra, normalized original likelihood and ALL marked terms. It is not a matrix transpose in the bare radial coordinate basis. The quadratic radial identity and explicit guard tail give one exact finite observable comparison on this unchanged actual auxiliary history, including mixed moments with actual fine marks. They do not give an inverse to arbitrary physical source transport; the actual source coefficient still needs the original complete fine density/contact scalar and short-read extraction. In particular direct insertion of the above signed mirror entry as a correction to \(L^{-4}(t_s/t_{s+1})^2\) in reverse Step §4 would be mathematically incorrect.

The actual physical O or Y may involve regenerated high source terms, exact singleton coordinate changes and compensated profiles. The previously proved null-free complete gauge block means no arbitrary lower field should be substituted, but does not identify this forward observation with the independently normalized physical field. The result is a true nonflat first-jet and guarded numerical supplier for a particular original raw terminal gauge probe; no new physical coefficient, nonperturbative flat remainder or E12 grade follows.

## 6. Same conclusion for the output repaired gauge stencil, without differentiating repair

Repair overlap_occupied_repair_dec24.md blob 675aca93ccc4f06c717cfcd21657901feff34368 §1 gives the actual measurable repaired links \(U_*(U,\zeta)\) with independent instruction/frame probability and preservation of each raw link whenever its fixed local input window has all plaquette chords ≤t_rep. Include the union of the actual output repair windows of the finitely many clover edges, as well as the incident-face stencil guard. The mask \(\chi(U)\) remains the same original raw guard as in §4. Consider the specific scalar difference
\[
 \int \chi(U)\,[F_p(U_*)\cdot F_q(U_*)-F_p(U)\cdot F_q(U)]
                 \,d\mu_\tau(U\mid Q)\,d\zeta/t_s^2.
\]
The repair law and its finite windows are independent of Q; the repair map may be Borel discontinuous in U and no derivative of it is taken. It is bounded, and the difference is supported on failure of at least one raw plaquette at threshold t_rep in that finite enlarged stencil. For the actual Common delayed cap, t_s≤t_rep at sufficiently weak levels (include both adjacent repair windows/cap thresholds as in Step §2 Domains and flat data). The bound (A) therefore holds for this difference too, with the actual enlarged stencil constant. The derivative is on the original conditional likelihood only, including the actual normalized frame/instruction average. Its gradient at identity vanishes by the gauge/color covariance of the repair law, not at fixed arbitrary nontransforming frames. Thus the actual fine predictor gradient again drops from the Hessian. If the larger window involves additional finite geometry constants, Step §1(3),(4) explicitly includes the neighboring repair constants and windows in its admissible delay; for this fixed stencil their costs are subpower and the exponential tail remains all-power-small. This also proves the same positive signed raw E mirror coefficient for the **output repaired gauge-only terminal probe with the original guard**, under these original local cap conditions.

This does not treat the compatible fine-column clipping \(V_f(U,V,\zeta)\), which depends on both levels, or a paired reference ket contraction. Those cannot be reduced by this fixed-output derivative proof. Neither is needed for the particular gauge-only terminal scalar with an already-formed fine source ket, where the canonical bra is exactly invariant through the whole substitution. The β-band used in §4 follows directly from Common Step §4: \(3x_s/4\le c_s\le3x_s/2,\ |\beta_s-c_s|<3x_s/(1+\log x_s)^{30}\), with actual real fit in the smaller disks. Thus the original positive finite κ yields the stated \(\tau t_s^2\ge c S_s^2\) without an independently chosen coupling.

## 7. Full local compact coordinate subtraction on this forward probe, and the precise short-support limit

For clarity, the notation \(P_{FF}^{\rm fine}\) in (A) is the complete finite local Taylor test in the original Fields(3)/Step §2 coordinates. The original numerical operator named P is applied only to its actual **short regular entries**. A forward conditional probe produces a finite function whose genuine fine predictor-window radius is O_J(L). It need not already be a short entry of the original fine marked array. In this note no equality to a separately truncated P-short reading is used.

Nevertheless the exact finite local gauge-only compact restoration of this complete probe can be performed in the prescribed original stencil coordinates. Write A(V) for the complete forward guarded gauge scalar at one specified root, including its actual predictor/tag integration and, if used, output repair. It has zero first differential at flat by constant color invariance and no slots. Let a=A(1) be the actual scalar value at identity (not the vacuum expectation). Let v be its complete curvature quadratic coordinate vector, computed by §§2–4 with the guarded error bound. Define
\[
 R(V)=A(V)-a-\sum_{p\le q} v_{pq}\,t_{s+1}^{-2}F_p(V)\cdot F_q(V)\,
                                     \chi^{\,\mathrm{fine}}_{pq}(V).
\]
The last factors are exactly the original fine stencils of Step §1(1), not a different source normalization. The fixed fine good indicators are one in the actual flat chart and Lemma1(c) gives their identity quadratic read in the original testing units. Hence the full finite Taylor reading of R has zero actual scalar constant, zero first differential and zero quadratic curvature read on every color/plane radial test. By gauge invariance this is the complete degree ≤2 fine constant/affine gauge test. It also has no P3 or P_partial spin coordinates, since the entire calculation and subtraction is scalar gauge-only. At a nonconstant external profile keep the explicit translated root profile and its identity scalar factor as before; the present top read was at a fixed root and constant profile. There is no implicit deletion of profile-dependent scalar terms. On a fully symmetrized E/T2 highest source the vector v is confined to the actual full two-chirality pure gauge representation by finite symmetry and the original null-free gauge block. This gives one true compact finite-observation subtraction, with an exact high remainder in the **complete Taylor** sense.

To promote this specific subtraction to the real reverse marked Columns fit would require aligning each original forward predictor support/list and its actual indicators against the fine **short** root registry before applying P. A difference in how long certificate paths are assigned cannot be discarded based solely on the equality of total Taylor reads. Moreover Columns acts on conditional fine marked densities at fixed output, not this terminal-observation adjoint. Neither missing step is supplied by the finite guard estimate. Thus no physical numerical singleton inverse or regenerated-contact coefficient is being claimed, even though the exact raw forward compact matrix is signed and the literal finite stencil guard is paid.


## Deterministic exact check

Accompanying check_np_native_forward_affine_first_jet_dec28.js checks the literal (8.35) affine path average by all 24 coordinate orders, the centered J-fold one-dimensional convolution law (which determines the exact product-law affine means), rooted first-order frame values, the averaged original forward bond derivative and all 24 oriented clover leaf jets. The doubled Lie link integrals avoid rational arithmetic; every operation uses BigInt. L=3,9,27 and J=6,7 are structural arithmetic fixtures of the real allowed local geometry, not a selected history. PASS 174 order-averaged paths, 3456 rooted bond means and 864 oriented loop first jets. This checker is supplementary to the primary literal Q_r identity and not a numerical evaluation of the gauge measure or physical fit.


## Independent review receipt

Separate mathematical referee 944math independently inspected the literal November extraction around (8.35) and its Q_r=Q_1+d'_0ψ conclusion, and accepted §§1–7 with the scope stated. Independent review verified centered affine L² circulation, original color basis cancellation, forward engineering (not reverse source scaling), exact fixed-output likelihood derivatives and all-power-small guard error, same actual repair-law output scalar difference with local cap, and full finite Taylor compact subtraction without asserting a short-entry numerical read. Exact guarded coefficients are the actual finite integrals; the tail supplies an enclosure rather than a fabricated numeric value. No selected-state physical coefficient or grade was accepted. Independent same-family review, not external refereeing.
