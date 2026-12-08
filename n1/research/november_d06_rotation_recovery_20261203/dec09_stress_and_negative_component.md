# December 9 Wilson input audit: exact product-stress improvement and strict-negative component obstruction

Issue #300 D06, PR #303, original Wilson–Majorana, human Renko6626. Input `e186468b49f9b0dbc7cf60607d0e4c912fc71607`, live main `0ad8d368ecaf69697e6b898e12d7faa3a0198e57`, actual new proof merge PR #416 `20c81a7a584bd7bbb7f075150311114b44cb6b7f`. Native Dot root, fresh_scope_audit and astra_measure analytic/source lanes, separate review and exact replay. This is a scoped D06 source audit, no change to other owners' work. No Codex. The actual original long scalar covariance remains open.

The new merged Wilson induction and stress results are relevant, but their precise hypotheses matter. Below we remove one local product residual in the new displacement Ward identity **exactly** and show a specific remaining antisymmetric correction. We also give a new all-strict-negative-mass corollary of the known flat transported-constant mass map: the positive, uniformly norm-three component class at m=0 cannot be carried unchanged through the negative selected strip on every held history.

## 1. Actual Wilson stress: one residual is an exact oriented-bond divergence

Use the original Wilson application §9 (29)–(31) of `n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md` blob `c0622959cf28b586e86b71bf18abdea4ca146998` at merged PR #416, not its overlap functional calculus. The source's all-field covariant displacement (4), complete source contacts (5), Haar contribution (8), gauge residual (21), and signed Ward (23) with Wilson replacements are retained. In the Wilson measure the gauge action is exactly S_W/g² with g²=4/β, original clover curvature F and no smooth collar multiplier. The unnormalized polynomial Ward holds at all masses and normalized original temporal AP identity in the source's positive partition interval |m|≤1/2592 (eventually true in any strict subpole negative strip). No extension of any overlap measure is used.

For periodic covariant adjoint fields A,B define the positive-direction increment product at a site x,
```
P_mu(A,B)(x) = (T_mu A(x)−A(x)) · (T_mu B(x)−B(x)).
```
Here T_mu is the periodic adjoint transporter of gauge curvatures, with orthogonal color action and no fermion seam. At x the *backward* increment is −Ad(U_(x−mu,mu)^−1) times the forward increment evaluated at x−mu. Color-dot orthogonality in the actual generator normalization Tr(T_a T_b)=−δ_ab/2 therefore gives
```
(T_mu† A−A)(x)·(T_mu† B−B)(x) = P_mu(A,B)(x−mu).
```
In the Wilson case the entire last two (increment-product) lines of (21) are thus exactly
```
R_prod,nu(x)=Σ_mu [B_(mu,nu)(x)−B_(mu,nu)(x−mu)],             (1)
B_(mu,nu)(x)= (1/2)Σ_rho P_mu(F_(mu,rho),F_(nu,rho))(x)
          −(δ_(mu,nu)/8)Σ_(rho,sigma)P_nu(F_(rho,sigma),F_(rho,sigma))(x).
```
This is a finite, gauge-invariant, all-field identity of the original curvature, not a small-plaquette or linearization estimate.

Periodicity of the displacement test ε gives
```
∑_x ε(x)R_prod,nu(x)
  = −∑_(x,mu) (ε(x+mu)−ε(x)) B_(mu,nu)(x).
```
Hence in the **actual** normalized Ward identity (23) with its Wilson replacements, replace T_(mu,nu)→T_(mu,nu)−g^-2 B_(mu,nu) and delete R_prod from the breaking term. The sign is fixed as written from the positive forward-difference stress smearing in (23). All source contacts, force mismatch, Bianchi term, full fermionic commutator difference and Haar Jacobian are untouched. No new source derivatives or divided singular Pfaffian are introduced.

This has a simple exact alternative form. Denote by T^g the original gauge bond stress (19) with coefficient g^-2, the average over x and x+mu of the site stress. Orthogonal transport of the second site to the first and expanding P give the improved gauge bond part
```
g² T'^g_(mu,nu)(x)
 = (1/2)Σ_rho [F_(mu,rho)·T_mu F_(nu,rho)
                      + (T_mu F_(mu,rho))·F_(nu,rho)]
   −(δ_(mu,nu)/4)Σ_(rho,sigma) F_(rho,sigma)·T_mu F_(rho,sigma).   (2)
```
All products in (2) are at x; all endpoint transports are actual and the same finite stencil. The replacement is a polarized nearest-bond product with the exact finite difference rule, not the site stress. It removes the separate product channel without any physical a-power estimate. In particular it does not remove the remaining force/Bianchi channels or the spin/fermion residual in the full angular identity.

## 2. Do not infer a symmetric improvement or automatic torque cancellation

Equation (2) depends on the direction of the bond. In fact even the *total* antisymmetric correction B is not an identically vanishing periodic divergence. On a large even four-torus N>8 choose distinct spatial directions μ,ν,ρ, k_mu=2π/N, k_nu=4π/N, all other k coordinates zero. Set all links to identity except the positive ρ-links
```
U_(x,rho)=exp[t cos(k·x) T_3],
```
with actual T_3=−iσ_3/2. These are compact commuting Cartan fields, periodic and arbitrarily weak for small real t; F_(mu,rho) and F_(nu,rho) are the only nonzero plane curvatures up to antisymmetry, along color3, and their transport differences are ordinary scalar differences. Put a(x)=t cos(k·x). For the actual four-clover in the source (4),
```
F_(mu,rho)^3(x)=sin((a(x+mu)−a(x))/2)+sin((a(x)−a(x−mu))/2)
              = −t sin k_mu sin(k·x)+O(t³),
```
with the analogous ν formula, by k_rho=0. The other two clover loop phases duplicate these two (each based at the same site by commuting transport). Under the same F normalization, no leading factor is omitted. Since 2k is nonzero on the torus, the spatial phase average of the squared sine difference along α is 2 sin²(k_alpha/2). The total torque of the gauge correction is consequently
```
∑_x (B_(mu,nu)−B_(nu,mu))(x)
  = V t² sin k_mu sin k_nu [sin²(k_mu/2)−sin²(k_nu/2)] + O(V t⁴).   (3)
```
The coefficient is strictly nonzero for N>8. Therefore this particular correction does not have an identically symmetric representative just by discarding a periodic divergence. The total difference of the *original gauge bond* stresses T^g_(mu,nu) and T^g_(nu,mu) vanishes by summing the site averages of the symmetric site tensor, so the same nonzero torque (times −g^-2) remains in the improved gauge tensor. This is a deterministic actual-field calculation, not a bound/obstruction for normalized quantum torque, the total improved gauge-plus-fermion stress, or the physical rotation limit. In particular vanishing at smooth physical spacing may still be possible after renormalization and contacts.

For gauge-only scalar spectators, the *whole* linear fermion shift K=½{ε,∇^c_ν} has trace zero and K^T C=−CK as in (4). At each fixed original U the undivided Berezin change with gauge spectator independent of λ gives zero insertion of λ^T C[K,D_W]λ; this remains true at physical Pfaffian zeros. This is a cancellation of the combined complete commutator, not of separate stress and breaking terms once decomposed. It leaves the derivative of the original gauge force/fermion determinant and supplies no extra decay for the scalar exterior covariance. For gluino-bearing sources the complete spinor source contacts still appear.

## 3. Exact strict-negative boundary of the newly preserved component class

The merged `n1/research/november_majorana_transfer_20261201/wilson_gaussian_mixture_step_dec09.md` blob `2b71a2fc89a1281b6aee9478d196638674e822a6` proves the actual full unintegrated Gaussian-mixture input class through ternary blocks on m=0, with Re D>=0, parallel-spinor kernel property, and output ||M||≤3 by (8)–(10). It uses the retained **unintegrated** positive scalar body, not the gauge marginal integrating all fermions. This is a valid source-specific partial C15 supplier, not a proof about normalized ordinary mass correlations. We now delimit its possible *unmodified all-field* transfer to our actual negative selected strict-subpole strip.

Use the literal original coisometric block and its normalized repeated kernel in `n1/research/stage30_20261124/wilson/exact_blocking.md`@ `8dacbdc8b7edef99362347318f66de3fa810fbcd` blob `e002bf79664cbee709479407f7ae9a9728935fc1` Eq(1),(9),(10). At width B=3^j, Q_B is the composition of actual covariant averages, Q_B Q_B†=I, c_B=(1−B^-1)/2, mean B^-1/2 Q_B λ. No intermediate inverse is necessary for the kernel composition. The flat thermal toron geometry and the same transported-constant mass map are **already in** `n1/research/cliff40_20261126/01/composed_kernel_and_gap.md` blob `46b6cabb52ad06fee881aea3240013379db37a42`, §2 Eq(10), §3 Eq(11), for its composed centered kernel. This is explicitly prior evidence, not rediscovered geometry claimed as new. Here use it on the modern exact forest block (same on the flat parallel sector), and derive a new *all-u first-crossing norm failure* for the reviewed December 9 class, with the actual strict-subpole calendar.

Choose original compact toron field with all elementary gauge plaquettes identity: all links I except the temporal seam has fundamental U=iσ_3. (For the all-AP auxiliary seam one can put that same commuting holonomy across each AP direction; physical statement here uses the original temporal AP.) In real adjoint color the seam rotation is diag(−1,−1,1); including fermion AP gives diag(+1,+1,−1). Thus the charged two-color subspace has periodic constant spinors, all 4 spin coordinates, forming an 8-dimensional complex space E. The neutral color has AP momenta. These links are actual original periodic gauge connections, not a changed spin structure. The toron field is a bad field for the *common m=0 good gap* of the signed lift; it is not an assertion about the conditional good probability or typical field.

At this field, D_W(m) on the full free Fourier sectors has square singular symbol
```
D†D(p)= [(m+W)^2 + ∑_mu sin² p_mu] I,
W=∑_mu v_mu, v_mu=1−cos p_mu,
(m+W)^2+∑ sin² p = m² + 2(1+m)W + 2∑_(mu<nu) v_mu v_nu.
```
For −1<m<0, the fine original matrix has actual singular floor exactly |m| (attained on E). No other fine zero occurs; at m=0 precisely E is the kernel, since all v_mu must vanish. Charge conjugation acts only on spin, so its skew pairing on E is nondegenerate and E has two color copies of the full spinor charge form. The oriented original Pfaffian has a factor m^4 there. Its complement has no zero at m=0, and on m>0 original positivity follows from accretivity and the real orientation. Crossing this even-order zero retains positive sign; thus p(U,m)>0 for −1<m<0 at this toron. These statements concern the original unlifted fine matrix and original physical Pfaffian, not the lifted scalar body or a positive reference determinant.

For v∈E, the complete Q_B transports a parallel spinor to B² times its coarse anchor; the fine/coarse norm ratio is precisely B² and Q_B†Q_B v=v. Its image E_B is again parallel in the original retained seam. The actual collapsed lift and its Schur matrix when defined are
```
A_B=D_W(m)+(B c_B)^−1 Q_B†Q_B,
M_B=c_B^-1 I−(B c_B²)^−1 Q_B A_B^-1 Q_B† .
```
On E, A_B=m+2/(B−1). On E_B, whenever the full A_B is invertible,
```
M_B = Bm/[1+(B−1)m/2].                                       (4)
```
This also follows by the original full normalized conditional composed covariance c_B I+B^-1 Q_B D^-1 Q_B† on this invertible fine field. We never require an inverse at A_B=0: the polynomial kernel remains defined there.

Take ANY m=−u in the actual common selected negative strip b_1/β≤u≤b_2/β with fixed 0<b_1<b_2<b_pole; for sufficiently large cutoff u<1. On the actual admissible sequence N=36·3^(2n), β=4log N/K, take the first ternary width B≥3 such that t_B=(B−1)u/2≥1, and t_1=0. It obeys B≤3(1+2/u)=O(β); hence B divides N with even coarse periods and is admitted for all large n. At the crossing,
```
t_B=3 t_(B/3)+u < 3+u .
```
If t_B=1, the full A_B has a kernel containing E. If t_B>1 and A_B is invertible, its effective parallel eigenvalue is
```
M_B|E_B = (2 t_B+u)/(t_B−1) > 3                              (5)
```
because t_B<3+u. If any earlier lifted component is singular, the unmodified component construction already failed earlier. If they are all invertible through this B, the exact composition of normalized kernels at this fixed field yields the same Gaussian Schur matrix and nonzero scalar body (uniqueness of the quadratic coefficient of a Gaussian with nonzero body). Thus (5) disproves preservation of the *same norm bound three* through the admitted sequence for every mass in this negative strip on all held backgrounds, not merely masses selected to hit the pole. Even before crossing the negative effective parallel mass fails accretivity. At invertible failure the strict inequality persists in an open fine-field neighborhood by continuity and original p>0; no lower probability at running cutoff is asserted. This all-field limitation is stronger than the already stated nonnegative-mass hypothesis but is not an objection to the valid m=0 theorem.

## 4. Pole calendar, actual saturated output, and normalization distinction

There are actual exact-pole subsequences within any strict strip. Choose an interior c∈(b_1,b_2), B_j=3^j, and n_j the nearest integer to [cK(B_j−1)/8−log36]/(2log3) for large j. Then m_j=−2/(B_j−1), β_j=4(log36+2n_j log3)/K and
```
β_j |m_j| = 8(log36+2n_j log3)/(K(B_j−1)) → c .
```
All fine periods N_j=36·3^(2n_j) permit B_j and have even coarse temporal period; m_j is in the strip. This special choice need not be the actual mass selected by the covariance estimate. The all-u bound (5) does not depend on that choice.

At exact pole, if preceding lifts were invertible the previous parallel effective mass M_(B/3)=−1, so the final ternary lift (adds Q†Q on this sector) is singular. The fixed-history output at retained field χ=0 has precisely zero scalar body c_B^(6V_B) Pf(C_f A_B)/Pf(C_f). But its complete retained-source polynomial is nonzero, since integrating all retained χ with the unit-normalized original kernel gives the strictly positive original p(U,m). More explicitly E, E_B reduce the spin-trivial projectors and skew charge forms; their complements are orthogonal and charge invariant. On E the fine quadratic is zero at the pole and only the invertible cross pairing to χ_(E_B) remains, with coefficient B^-1/2/c_B times the nondegenerate C form. Integrating the 8 fine modes yields a nonzero top degree-eight χ_(E_B) monomial as a factor, times the complete remaining polynomial. Additional complementary singularities are not ruled out; the complete minimum degree is ≥8, not claimed exactly 8. This is a retained saturation sector, not a defect of the unit-normalized polynomial map.

Continuity at this fixed finite N and m makes any pointwise constant-coefficient-normalized bound relative to the fixed-history zero-field body fail even on full-Haar-measure neighborhoods of this pole: top retained coefficient (equivalently its Berezin integral) stays nonzero and the body tends to zero. A positive-component bound of the form |coefficient|≤C·body with finite fixed C cannot hold a.e. in that neighborhood. Nor can the fixed-history component formula be continued as a finite Gaussian matrix at the pole. This does not exclude regrouping/gauge-integrating such histories into a completely different positive mixture or paying bad fields by native comass, and is **not** a failure of the original signed source law. In particular the toron is not in the common m=0 gapped good domain used by our R78 positive proxy; no actual D06 bad probability or covariance obstruction is established.

## 5. Actual missing boundary estimate and scope of the rest of PR416

We separately inspected `wilson_conditional_quadratic_domain_dec09.md` blob `e705df85605cb52aa8e0f01e0dc986a9f8345e08`, (2),(3),(9),(10): m≥0 pointwise positive Pf and accretive inverse, fiber denominator strictly positive but no lower bound. The actual physical valence tower `wilson_conditional_valence_tower_dec09.md` blob `2c0bef2e5532383a30184da25e2af7a4600b5128`, (2)–(7),(11)–(18) uses zero-mass sea and positive physical valence masses in the external row filters. Its bounded-source summed conditional increments do not give uniform scale-tail decay and do not bound the unfiltered local physical scalar mass composite. For example at width one the physical counting row norm is ≤a^1/2 M_i. The mass insertion a diag(f(ax)) on all twelve spin/color components has counting nuclear norm 12aΣ_x|f(ax)| (multiplication by the unitary charge form does not change this). Any sum of rank-one ordered row pairs producing it, with the displayed row norm convention, must pay Σ M_i M_j≥12Σ|f(ax)|, order a^-4 on nonzero fixed compact physical support. Antisymmetrizing a rank-one pair only changes a fixed factor. This is a limitation of using those generic finite-row bounds by summation, not a restriction on possible sharper scalar trace cancellations. The strict-negative sea is a separate missing hypothesis.

`wilson_spatial_pressure_dec09.md` blob `a67208ef6c3a98a2ab31c75c3fdc72eabb8d2c9b` proves cut-interpolation spatial pressure and its uniform temporal surface remainder for nonnegative mass, not a source-specific conditional second derivative on R80's held collar. Positivity of a full thermal trace does not by itself give the pointwise sea positivity used in the weighted cut interpolation; the R78 native comass comparison was not proved for every interpolated cut. The vacuum-sector result `wilson_joint_vacuum_sector_dec09.md` blob `30b741d536c376d5ed335c6ce88652e21b12a73e` concerns the bare-zero common bounded spatial Wilson-history law, not our changing microscopic q_r; no nontrivial renormalized scalar long-range mixing follows. The actual E14 Ward has one exact further absorption in §1 above, but does not bound those normalized correlations, including the force/Bianchi and remaining angular terms.

In the actual positive finite-range μ_r of R80, for fixed guarded cube B, write L=−βE+F_r and P_B conditional expectation. For boundary unit left derivative X_e, S_e=E_B X_e L. Compact differentiation of the conditional partition gives X_e S_e=E_B X_e²L+Var_B(X_eL); exterior Haar integration by parts in the exact marginal gives E Var_B(X_e L)=−E X_e²L−E|S_e|². Actual finite-rank polynomial force bounds give only a per-edge polyβ upper, independent of b but with no decay. With selected unconditional static covariance sup M, the deterministic-profile Riesz inequality
```
∑_(x in guard) |E Cov_B(f_x,X_e L)|²
   ≤ M E Var_B(X_e L)
```
follows by contracting the conditional-mean projection in L² and Cauchy. It does NOT bound ∑ E|Cov_B|², whose dual coefficients depend on the held exterior, outside the actual deterministic-profile PSD hypothesis. This was the independently tried boundary-Fisher route; it yields no new a-power.

PR #268 inspected `33bb8380dc2d65985684106ec67afbb1f45a0c1a` vs `ad85e8a0aa6f307c1ad9f984f2318245c927ed5d` adds only overlap b02_native_chiral_local_mass_marks_1812.md blob `9f05c6aae6fae055755e234e56f7ad7cb4e2630b` (positive chiral occupancy process, fixed-history and outer covariance distinct), rg_native_entire_jump_row_pressure_1842.md blob `c429b3b2fc7f4e9b6c86853ba7d77e61236d7afb` (overlap compensated cavity index law). Neither supplies original Wilson exterior covariance. The November pinned original Gaussian-mixture source audit reads QCD@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, proof/YM/Massive/Reservoir/Pixels.lean blob a936323955675217d8411c3479c583acbffd609d, visible_ratio and active_step from the new owner notes; actual-run/normalization and source covariance prerequisites remain specific. No automatic donor transfer.

Main now `0ad8d368ecaf69697e6b898e12d7faa3a0198e57` merged canonical assessment PR #417: map1.7.0 Wilson **56.58/100** (+5 C15,C17,C18,D12,E13,E14,E15 default partial), overlap **53.9** (+0.5 E14), D06 remains 0.5/1. No score change in this packet. Neither merged proof nor reference auxiliary Gaussian establishes the original critical mass or needed physical source covariance.

Next attack actual R80 guard-mean variance ≤polyβ b^(-6−η), boundary response decay p>6, or a genuine source-weighted nonlinear compensation for (3). Do not presume uniform pointwise Gaussian component propagation at negative physical mass, and do not substitute unfiltered mass sources by the owner's valence dictionary. No G registration or other route change.

