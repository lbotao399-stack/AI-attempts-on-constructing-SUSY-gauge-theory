# The actual generated Majorana operator is not a global adjoint-link-only function

Task cliff40-04, Issue #138 / PR #274 (head 6d3d0952ae2c8afebc63260242583354beab8a75), C15. Human operator Renko6626; ChatGPT Dot independent counterexample author. Actual original bare ratio-three first gauge/fermion shell, zero bare mass, original site/bond choices and fundamental SU2 noise, original thermal seam and all twelve coordinates. This is a source-class mismatch for the literal global adjoint-only atom class in PR273, not failure of all possible support analytic estimates. The analytic author environment was unavailable at drafting; executable companions were reconstructed and independently replayed by astra_referee (see §5).

Pins: PR273 science 3bb55e9d8bcac47b470df4d5cfb77947ad13a632 n1/research/cliff40_20261126/04/effective_inverse_locality_and_jets.md §1.1(4)-(7), §2.1 Def2.1 (9)-(12), Theorem1 (17). PR274 above; #137 0e175ed47901ee45e0e6d9fbf9d54a6476915191, admitted_curved_history.md (19),(24); #135 dcca26f87e9dd50114da3be53f0aa06591ec14cc, composed_kernel_and_gap.md. Original W5 a901387556ac578738baa8c5e0c5360bcc865656, conditional_measure/odd_ratio_and_complex_tube.md (7),(10)-(13), operator/open_covariance_supplier.md (11). October archive yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/Block.lean 53-69,123, YM/Branch/Covariant.lean (same-label full covariance); YM/RG/Masks.lean actual fundamental plaquette flags. PR208 current source pin e4839f6c9cc57e21d0992fafc54f5c765ddc9d18, /09/frustrated_central_fixed_V.md §§1–4 esp (2),(3), /09/all_v_orbit_quadratic_gap.md §5, /09/central_rough_next_pin_gap.md (7), /09/dense_rough_marginal.md and /09/gauge_fixed_rough_boundary.md (24).

## 1. Actual two targets with the same adjoint links

Fix one actual ratio L=3 (direct and composed coincide at one ratio-three step) and actual next ratio L'=3, fixed branch patch J≥4 with the original Patch.Branches receipt and positive pin p, zero bare mass. The incoming interaction is precisely W=0. Take actual compatible common coarse side n divisible by 12, arbitrarily large, fine side Ln and next side n/3. Respect original patch nonwrapping and any needed actual n≥100(1+B) margin. Spatial directions 1,2, temporal direction 0. In the actual raw original positive first-shell fixed-V conditional law write
  ν_V(dU,t) ∝ A_0(U) ℓ(U,t) exp[-β H_V(U,t)] dHaar(U),
  H_V=Σ_f price(U_f)+p Σ_b price(V_b P_b(U,t)^−1).
A_0 is the oriented bare Pf ratio including fixed dilation, strictly positive at the original accretive bare fluctuation at m=0; all original tags ℓ retained with sum one and original noise normalizer cancels. In particular the noise is fundamental SU2 (Block.lean 53–69), not an adjoint noise weight.

Use V_I every link identity and the actual fully frustrated central output V_π, with V_(X,1)=I, V_(X,2)=(-I)^{X_1}, V_(X,3)=V_(X,0)=I. Every (1,2) fundamental plaquette is −I, so V_π is genuinely dense/deep rough at physical threshold <2. All its adjoint links nevertheless equal those of V_I (identity), including the identical field-independent spin seam signs. PR273 Def2.1 explicitly uses only oriented signed adjoint matrices as the link dependence of its atoms and volume-independent amplitudes independent of all link values. For any such globally defined family at fixed m, value on V_I and V_π must be equal coefficient by coefficient. This is a literal structural restriction, independent of how many atoms or how strong the locality estimates are.

Take p fixed in the explicit small positive range p≤2/M in PR208 frustrated_central_fixed_V §4, with full patch box R=(J+4)L and M=(2R+1)^4. The actual KernelChoices requires penalty_pos, so this is a nonempty permitted bounded-step parameter subfamily with all other Branches data fixed; no claim that a particular previously issued calendar chooses it. Both p and all geometry constants are fixed before β,n increase. The source density proof under the actual branch receipts gives δ>0 and d_*=(√2−1)/(4M)>0 independent of n, and e=p(√2−1)/2, such that after sufficient β,
  ν_{Vπ}{D≤d_* N}≤exp(−β e N/4),
  D=#{fine positive residual links with chord distance to {±I}>δ}, N=n^4.
This is actual same-V conditional probability using full fundamental Wilson/Pf/all-tag law, not coarse marginal rarity. The proof is valid in the rooted tree gauge; define root-fixed H via a deterministic in-cell rooted lex tree of shortest paths. Original forest slice and root-fixed covariance justify it: Haar disintegrates through Forest.pack, P unchanged under H at fixed V and same labels, and retained D is unchanged at its root endpoints. The density proof uses every residual edge on that slice and does not require a fixed edge type or translation symmetry. We use its volume-uniform lower Eν D/N≥d_*[1−exp(−βeN/4)]≥d_*/2 for large fixed β.

## 2. Deterministic lower: noncentral residuals force actual retained Schur energy

At each actual compact U, M=D_W(0,U)+Q_U^T Q_U, D(U)=L[I−Q_U M^−1 Q_U^T]. The actual degree-two output from normalized retained polynomial E_{ν_V} exp(−χ^T C D(U)χ/2) is D_out(V)=E_{ν_V} D(U); logarithm degree two is the same because the source polynomial has scalar body one. No independent normalized factors or other source rows discarded: we are extracting that exact coefficient at external source zero from the full original polynomial. For any deterministic v on the retained spin-color space put u=M^−1 Q^T v. The exact massless Wilson Hermitian part identity and Schur completion give
  H_U(v):=Re⟨v,D(U)v⟩=L[A^2+E/2],
  A=||v−Qu||, E=Σ_{positive fine e=xy}||u_x−T_e(U)u_y||²,
where T_e is the actual signed orthogonal adjoint transporter. Neither normality nor curved Q coisometry is assumed.

In the rooted tree slice, every internal tree link is identity. Relocate the thermal seam to the boundary of centered cells by the original exact signed basis change on all levels, so no internal cell path meets it; this is the matched seam convention in PR208 central_rough_next_pin_gap §1 and all_v_orbit §5. Let ell=2(L−1). For each cell X with root r_X, define E_X to be its internal positive fine-edge contribution to E; Σ_X E_X≤E. Every root-to-site lex tree path and each actual shortest path in Q has length≤ell inside X. For y∈X, by telescoping along the tree,
  ||u_y−u_{r_X}||≤sqrt(ell E_X).
For each actual shortest transporter W_path, unitary telescoping also gives ||W_path u_y−u_{r_X}||≤sqrt(ell E_X). The literal Q row coefficient is L^-2 at every one of L^4 endpoints, with positive normalized shortest-path average; thus
  ||(Qu)_X−L²u_{r_X}||≤L² sqrt(ell E_X).
Set w_y=L^-2 v_X throughout X, a_X=||v_X−(Qu)_X||. These give
  ||u_y−w_y||≤ L^-2 a_X+2 sqrt(ell E_X).
Squaring with (a+b)^2≤2a²+2b², summing L^4 sites of X and then cells yields
  ||u−w||² ≤ 2A²+8L^4 ell E.
For any positive fine bond use the 3-term triangle/Cauchy:
  ||w_x−T_e w_y||²≤3||u_x−T_e u_y||²+3||w_x−u_x||²+3||w_y−u_y||².
There are 8 endpoint occurrences per fine site, counting multiplicity, so
  Σ_e ||w_x−T_e w_y||² ≤ 3E+24||u−w||²
      ≤48 A²+(3+192 L^4 ell)E
      ≤(A_L/L) H_U(v), A_L=6+384 L^4 ell.
No bound on local posterior averages or probabilistic independence entered this inequality.

Now choose the twelve deterministic thermal coarse test vectors v_X^{(a)}=ξ_X e_a, ξ_X=exp(iπ X_0/n), a=1,...,12 in the fixed orthonormal spin/color coordinate basis. Each has norm sqrt(N); the normalized vectors v^{(a)}/sqrt(N) are legal orthonormal single-thermal plane waves. If e connects fine parent cells X,Y, write R_e=Ad(Z_e) tensored with spin identity, T_e=s_e R_e with the exact thermal sign. Then summing a in the fine w-difference,
  Σ_a ||w_x^{(a)}−T_e w_y^{(a)}||² =L^-4 ||I−θ_e R_e||_HS²,
  θ_e=s_e ξ_Y/ξ_X.
For each positive fine link θ_e=1 unless it crosses a temporal parent boundary, in which case θ_e=exp(iπ/n), including the AP seam: at wrap ξ_0/ξ_{n−1}=−exp(iπ/n) and s_e=−1. Therefore |θ_e−1|≤π/n. Since the fiber has dimension 12, the 2-term square inequality and orthogonality give
  ||I−R_e||_HS² ≤2||I−θ_e R_e||_HS²+24π²/n².
Sum all 4 L^4 N fine positive bonds and the preceding energy inequality to obtain the deterministic relation
  Σ_e ||I−R_e||_HS²
      ≤ 2 L³ A_L Σ_{a=1}^{12} H_U(v^{(a)})+96 L^4 N π²/n².       (*)
For a unit quaternion Z_e=(q0,q_vec), tr Ad(Z_e)=4 q0²−1, so ||I−R_e||_HS²=4·[2(3−tr Ad)]=32(1−q0²). Chord distance to center satisfies d_center²=2(1−|q0|). If d_center>δ then ||I−R_e||_HS²≥16δ². Thus the left side of (*) has expectation at Vπ at least16δ² E D≥8δ² d_* N at large β. Choose n sufficiently large that 96 L^4 π²/n²≤4δ² d_* (possible independently of β at fixed geometry, and can also satisfy every required large period margin). By (*) and exact D_out extraction,
  Σ_a Re⟨v^{(a)}/sqrt(N), D_out(Vπ) v^{(a)}/sqrt(N)⟩
      ≥ c_*:=2δ² d_* /(L³ A_L)>0.                              (**)
This is a true actual first-shell conditional generated quadratic energy lower; not an assertion about fixed configurations or convexity of the inverse.

## 3. Compare to actual flat target and preserve genuine next-pin gap

For V_I, prior PR208 all_v_orbit_quadratic_gap §5 uses the actual uniform fixed-flat RMS lemma (actual_local_rms_bridge §7) under the original positive normalized bare measure, obtaining for exactly these normalized coarse thermal vectors (same phase convention) the upper bound
  Re⟨v^{(a)}/sqrt(N), D_out(V_I) v^{(a)}/sqrt(N)⟩
      ≤ C(L,J,p) (logβ/β+n^-2).
This is uniform in all sufficiently large compatible periods, no global-good event. It follows via deterministic extension w=Q_0^T v, residual resolvent with actual uniform bare gap, and exact Schur energy. Thus choose fixed sufficiently large β and arbitrarily large compatible n such that the sum over all 12 is ≤c_*/2. Equation (**) implies the actual generated operators differ, even quantitatively
  ||D_out(Vπ)−D_out(V_I)||_op ≥ c_*/24,
since the trace of the Hermitian difference on the twelve orthonormal vectors is at least c_*/2 and each diagonal absolute is bounded by the operator norm.

Both outputs retain a genuine volume-independent next-pin accretive gap. Indeed PR208 central_rough_next_pin_gap (7) proves for every literal central V, including V_I,Vπ, with the actual next Q'(V) (Q'_0 for these identical adjoint fields):
  Re[D_out(V,0)+Q'(V)^T Q'(V)] ≥ g_cent I,
  g_cent=min(1,1/(3 C_L C')), C_L=max(40,10L^4(8ell+L))/L, C'=L'^3(L'^2−1)/8.
It uses exact same-label full global SU2 conjugation invariance at fixed central V and the physical Schur energy, not rare-event estimates. Thus there is no missing bare positivity/gap in these two concrete actual output fields; both satisfy a real accretivity hypothesis of the form of PR273 Theorem1 (17). The same Q pin and physical contacts are identical between the two outputs, so adding Q'^T Q' cannot remove the difference.

## 4. Precise consequence and boundary

Any globally defined PR273 Def2.1 sum depending only on the signed adjoint V link matrices gives the same matrix at V_I,Vπ. The two actual generated matrices do not. Therefore the literal global representation class A_k is not a general representation of the actual (even bare-input) generated one-step operator over all compact physical outputs. This is strictly stronger than an arbitrary operator-gap perturbation: actual finite-volume original normalized law produces both values, at fixed positive p satisfying an explicit allowed small-pin inequality, original mass zero, every spin/color coordinate, unchanged thermal seam, and actual positive next pin at both targets.

This does NOT contradict the conditional theorem on A_k, nor prove that the actual generated operator on the smaller weak fundamental Healthy domain cannot be represented by adjoint-local germs there. The fundamental masks flag Vπ everywhere; no claim the rough Vπ satisfies the stricter #137(19) norm closeness to the free reference (even though its adjoint link deviation is exactly zero). Nor claim a specific issued calendar has p≤2/M, or that actual interacting later signed output fails. A valid effective class can include genuine fundamental (center-sensitive) link functions/atoms, with their full read supports and analytic SU2 complexified germs; their actual generated admission and rough complement still need proof. Not a bare zero-mode (PR263), high-jet perturbation (PR248), finite-shell denominator comparison (PR253), or a statement about local long-distance mixing. No score or criterion change.

### Generic finite-pin corollary

At one fixed finite n and β from the strictly separated pair above, fix all other original branch parameters. In the original October Patch.lean 37–44, 109, 143–155 and 171–185, only positivity tests mention the penalty field; usesMin and usesBest use frame_cut and predictor_cut, eligible uses axial_factor, and Branches asserts exactly uniqueness and eligibility for those same predicates. Thus changing the positive penalty p alone leaves the actual predictors, frame and bond probabilities and Branches receipt unchanged. Block.lean 53–69 puts p solely in the fundamental noise exponential and its common normalization. At finite fixed n,β the scalar positive denominator and the integral of the bounded bare Schur matrix are entire functions of complex p before taking their ratio (bounded finite Haar/tag integral, use termwise exponential domination on compact p disks). The deterministic noise normalizer cancels. Both real positive-p scalar denominators stay strictly positive; hence the actual trace-test difference of §3 is real analytic on the connected positive p interval. It is nonzero at the chosen small p_0, so its zeros are discrete there. In particular the literal adjoint-only mismatch holds for generic positive p at that one fixed finite geometry and β. This is not a uniform lower bound for arbitrary p or a conclusion for any specified issued p/calendar.

## 5. Verification and independent review

Lean supporting scalar inequalities in CenterSensitiveGeneratedOperator.lean: site_square, bond_square, schur_budget, center_lower, energy_extract and twelve_test_bound. Independent astra_referee reconstructed the two code files and replayed under Lean4.36/Mathlib4.36: Lean6 all standard axioms only, exit 0 with no warnings; exact Python150528 central-flux faces, 300 rational quaternion Hilbert-Schmidt controls, 360 AP phase controls and 24 actual all-shortest-path centered cell energy controls, total 151212, exit 0. Final file hashes after newline reconstruction: Lean 9e23a71a58131649cc492c4ff8f9c8f004ed643390179e45e92f71a582c31cad; Python 522b9840fe864b40289ab79f2c007b4e9129702b5fb1809bfeb34c6c4486298c. These finite controls verify supporting scalar and geometry algebra, not actual conditional Haar quadrature or the written analytic theorem.

Independent AI reviewer astra_referee checked the actual PR273 Def2.1 signed adjoint-only class, #137 complete norm comparison, original Patch.KernelChoices p positivity and independence, fixed p noncentral density and actual all-flat RMS and next-pin gap at exact PR208 pin, physical Schur identity and lex tree/Q path, full twelve-component HS and original AP seam, constants and lower separation. The generic finite-pin analytic corollary uses the separately verified literal branch independence and finite positive denominators. Scope: no actual later interacting output or all-good admissibility theorem, no human referee or criterion change. No GitHub writes by this author.
