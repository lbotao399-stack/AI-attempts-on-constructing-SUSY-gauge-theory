# T12 actual first empty-label held Gaussian score: explicit native client

Private source proposal, no replay or score. This is the actual first derivative physical scalar primitive after the held-coordinate change (12.6), not a theorem assuming an arbitrary score F.

Exact pins at merge 242293291c0ea776ffe91c13b3eab3609ccdd84a, n1/research/:
- native_referee_source_packet117_20261230/OriginalActualRowsHeldDensity432.lean af62925aca7339d413f206ccf70795a96ed8fe98 (literal actual rows held density/score derivative/price).
- packet116 OriginalActualSelectedRowsScoreJets432.lean afa187500754f96e5fb69fafa49da19655d1e847; packet114 OriginalActualSelectedFirstScoreSource432.lean 3cefb76a35c1fde708e3abdec8ca2b68380d8769; packet115 OriginalActualHeldGaussianMomentBinding432.lean 09685360fa84aca8f9a1cf8c7c9769a2d79bf8fa.
- target_many_fields_20261231/research/ActualSelectedUsedCoordinateMarginal432.lean 4dfa39f1f9250573cd6bce5456ba9d01c4aa4657; ActualLemma11UsedMarginalExtraction432.lean 71b498dc97e7880cb835497e3ebea43c6f3fedeb; ActualCompoundSelectedRowsWindows432.lean 3bf7a3e910c9b88f7135892ca636a212a4516d20.
- native_referee_source_packet224_20261231/ActualChronologicalPhysicalHeldChart432.lean 3cbd2307f51a3e3940792c5872ee602feb5248d0; packet190 native-drafts/numerical/ActualSelectedRareScoreReceiver432.lean 4628abc44aeaac76bfce904a8822c0cc2e5760aa.
- native_referee_source_packet203_20261231/native-drafts/ActualPhysicalRowMatrixRegistration432.lean 05e4e99149daa35fe26157b0644bec4ff68efc4c.
- local current source-only drafts d01-target-native/ActualCompatibleSmoothClip432.lean and ActualFrameExpScalarAndChord432.lean supply actualClipVector, actualClipAsinFactor and actualFrameExpGroup. ActualOwnerOriginalHeldHaar432.ownerSourceHaarPreserving supplies literal Paper↔native normalized Haar equivalence. No claim of compiled exp-chart density.

## 1. Explicit missing physical chart scalar leaf

Color order actualFrameExpQuat uses quaternion vector (a2,a1,a0), but actualClipVector(u)=[Im u00,Re u01,Im u01]. Hence actual protected log color function is:

    def actualProtectedRelativeLog3 (u : OldSU2) (c : Fin 3) : ℝ :=
      actualClipAsinFactor (actualClipNormSq u) *
        (if c = 0 then actualClipVector u 2 else
         if c = 1 then actualClipVector u 1 else actualClipVector u 0)

On actual positive q0>1/2 chart only. Define actual normalized Haar density:

    def actualProtectedHaar3 (a : Fin 3 → ℝ) : ℝ :=
      ((2 * Real.pi^2)⁻¹) *
        (actualFrameSincSeries (∑ c, (a c)^2))^2

Mathematical proof: if r=√Σa²<π/3, the actual exponential quaternion is (cos r,(sin r/r)*(a2,a1,a0)); actualClipNormSq=sin²r; removable integral actualClipAsinFactor(s)=∫₀¹(1−s t²)^−1/2 dt equals r/sin r, at zero 1. Thus actualProtectedRelativeLog3(actualFrameExpGroup a)=a exactly. Haar on normalized SU2 is normalized S³ surface measure (quaternion multiplication orthogonal); polar derivative has radial unit speed and two angular factors sin r/r; sphere area 2π². This is physical pushforward density via actual sourceLink Haar equivalence. Smooth and positive on smaller protected radius; all fixed derivatives bounded. Native remaining chart lemma: prove this exact exp/log inverse on actual protected cap and actual normalized Haar coordinate pushforward with its smoothness/derivative, not a different group or free log score assumption. No claim across off-cap guard. One Haar inverse factor per held LINK; g⁻3 per full three-color held link. Partial colors cannot be changed to full group Haar.

## 2. Actual selected rows and used component

Full w=compoundWindows N M L sites cutN r tree radius. Xaff(s,h) is literal registeredFirstInput on its actual copied physical gauge/repaired tag/actual predictor at real direction s. rows(s)=compoundSelectedRows N M L sites cutN r tree rawFrozen(s) Xaff(s) wChannel (compoundActualCurvatureDerivative N M cutFine Xaff(s)) actualDQ(s) sf sb. rawFrozen is actual protected relative log of physically held frozen UF vs copy at s, once folded into offset. sf/sb fixed true selected parent potential masks before coefficients. Actual DQ in the original affine row (10.15) is the **right-trivialized predictor derivative**, not the full nonlinear derivative of the physical noise curvature. The literal rawAffineCoeff noise is −√κ DQ with
\[
D_Q(b,c;e,c')=\mathrm{colorCoeff}_c[(D_{a_{e,c'}}Q_b)Q_b^{-1}].
\]
For comparison, the physical nonlinear derivative of W_bQ_b^{-1} at fixed W_b is −W_bQ_b^{-1}(D_a Q_b)Q_b^{-1}. This extra W_bQ_b^{-1} is not in the original affine row. It enters the separately retained off-flat nonlinear remainder; for Q(a)=\exp K(a)\,\bar Q, W\bar Q^{-1}=\exp J, its second-order noise color term is −√κ(\tfrac12 K_2+\tfrac12[J_1,K_1]), with the commutator vanishing only when the actual J_1 does. This correction supersedes the original source-only §2 wording in #2512; see the independently checked measured affine cubic source in #2525. Exact selected fixed-tag predictor derivative still to register. Define actual Drows derivative componentwise by deriv of these actual L/f scalar functions, not given arbitrary derivative arrays.

U=actualSelectedUsedCoordinates zread on ONE actual connected component. wU=actualUsedCoordinateWindow w U, keeps w.active and patches literally unchanged and restricts loc to U; cov and mean restriction rfl. Consequently fullSelectedGram/Source still FULL selected physical system. Local dimensions in score use d=card U (≤C_L b⁴ cover), not all global active. O=compoundFullWindowRoster N radius; hO on wU follows compoundWindowRoster_match at actual i.val.

True held links Hlinks are union of literal hard-protector ARGUMENT links among selected occurrences, restricted to active links, with all 3 active colors used per link. J={i:U | (wU.loc i).1∈Hlinks}. Existing ActualDecoratedRead.frozenReads is SITE set/nonactive data, not J! Negative selector/window halo is read-only, not held coordinates. Need actual per-occurrence hardArgLinks bank in source roster. For e∈Hlinks let i(e,c) be unique actual used color coordinate. At evaluation s0 and z:U→ℝ set
\[
A_e(z,c)=wU.mean(rows(s_0))_{i(e,c)}+g z_{i(e,c)},\quad
U_H(z,e)=actualFrameExpGroup(A_e(z))\,sourceLink(\bar U(s_0,e)).
\]
This is actual physical held link at evaluation, not additional integration. At curve s define
\[
a_e(z,s)=actualProtectedRelativeLog3(U_H(z,e)sourceLink(\bar U(s,e))^{-1}),
\quad j_e(z,s)=actualProtectedHaar3(a_e(z,s)).
\]
For i∈J use a(z,s,i)=a_(physical link of i)(z,s,color i), else arbitrary zero unused. Exact exp/log lemma implies on live physical cap heldZ J g a (fun s=>wU.mean(rows s)) z s0=z, including held coords, while unheld z is unchanged by definition. Actual aJet,jJet=deriv of these functions. This precise equality is needed to apply score polynomial to Z of the same physical Gaussian (not to another shifted random vector). Physical measurable zero extension outside live only.

## 3. Actual native first derivative theorem client

With common ζ=β, y, fixed g=y^-1/2:
\[
C_U(s)=wU.cov(rows(s)),\quad Q_{int}(s)=y^{-1} C_U(s)^{-1},
\quad Q_{score}(s)=C_U(s)^{-1},\quad \alpha=\zeta/(2y).
\]
Use Q_score inside heldScore with α=ζ/(2y), Q_int in actual integrated density with ζ, no double factor y. Exact same real comparison covariance C0=(y/Re ζ) C_U(s0) satisfies (Re ζ • Q_int)*C0=1 with actual local cap. Actual normalized Gaussian density times held Haar inverse is exactly actualRowsHeldDensity κ α ..., where
\[
\kappa=g^{-|J|} y^{-d/2} [(\pi/(\zeta/2))^{1/2}]^{-d}.
\]
Derive from actualComplexPartitionExact at Q_int and det(Q_int)=y^-d det(C_U^-1). This κ is independent of s, correct principal complex phase; j is absolute normalized physical density. No separate local vacuum normalization.

Precise native client shape (candidate, invocation written against exact existing theorem; derivative data tied to above actual functions):
    
    theorem actualFirstEmptyHeldDensityDerivative
      (z : U → ℝ) (s0 : ℝ)
      (hL : ∀ r p, HasDerivAt (fun s => (rows s).L r p) ((Drows s0).L r p) s0)
      (hf : ∀ r, HasDerivAt (fun s => (rows s).f r) ((Drows s0).f r) s0)
      (hA : ∀ᶠ s in 𝓝 s0, (fullSelectedGram wU (rows s)).PosDef)
      (hC : ∀ᶠ s in 𝓝 s0, (wU.cov (rows s)).PosDef)
      (ha : ∀ i∈J, HasDerivAt (fun s => a z s i) (aJet z s0 i) s0)
      (hj : ∀ e : Hlinks, HasDerivAt (j z e) (jJet z s0 e) s0)
      (hjp : ∀ e : Hlinks, 0 < j z e s0) :
      HasDerivAt
        (actualRowsHeldDensity κ α wU rows J g (a z) z (j z))
        (actualRowsHeldDensity κ α wU rows J g (a z) z (j z) s0 *
          actualRowsHeldScore α wU rows (Drows s0) O J g (a z)
             (aJet z s0) z (j z) (jJet z s0) s0) s0 := by
      exact actual_rows_held_density_derivative κ α wU rows (Drows s0)
        O hO J g (a z) (aJet z s0) z (j z) (jJet z s0) s0
        hL hf hA hC ha hj hjp

The derivative statements concern exact literal rows and physical curve; actual row/path/predictor derivative registration and protected log/Haar derivative remain needed, not generic independent score hypotheses. Gram/cov positivity from actual selected gap and true principal submatrix. hO from compoundWindowRoster_match at i.val; no independent window. This is the existing exact receiver now specialized to a concrete actual compound chart and used bank.

For coefficient consumer define C′=covJet wU (rows s0) (Drows s0) O, m′=meanJet..., actual velocity u(z)=heldVelocity J g (aJet z s0) m′, Haar h(z)=haarPrice (j z) (jJet z s0) s0. Define exact protected score
    score := protectedScore live α (wU.cov(rows s0))⁻¹ C′ u h
on actual structural live domain and zero outside. On base live heldZ=z, so this is EXACT actualRowsHeldScore, not only a comparison function. actual_selected_rows_cov_mean_price at wU gives local RC derivative and mean bounds using true physical row anchors, original O and local W=max actual window cardinal; Fintype.card U not full active volume. actual_rows_held_score_price same local dimension, physical a′/mean′ divided by g only on J, Haar derivative once per link. actual_first_score_supplier gives literal P0=norm score, measurability and hP polynomial k=1 for actualChronologicalSelectedVector_integrated. Existing actualSelectedMarginal score L² uses true C_U, not principal precision. Higher derivative quantitative Cold2 note (separate research dossier), distinct labelled jets on same chart.

## 4. Actual rare combination

True selected failed companion representatives dedup by physical stored active LINK, not occurrence number. Each representative contributes all three actual used colors; form e : (image of true selected rare keys × Fin 3) ↪ U via unique physical loc. ActualSelectedRareScoreReceiver432.selectedRareCoordinate is exactly this image restriction; actualRareCompanionProductZero uses literal profile plateau and true actual event. Use same Q_int,C0 with score P0 in actualChronologicalSelectedVector_integrated: hQ/hC/hcap from actualHeldLocalPrecision_supply and real comparison C0, hscore exact protected score on live, hP from actual_first_score_supplier, ratio/rare actual supports. This addresses one physical empty-label guarded scalar score primitive with precise actual arguments. Remaining native supplier: typed per-occurrence hardArgLinks and selected rare three-color banks, protected chart log inverse and normalized Haar pullback/actual row derivatives. Current receiver _does not_ infer these physical registers from arbitrary sites. No branch/score.

