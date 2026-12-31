import TargetReconstruction.Statements.AuxiliarySplit
import TargetAuxiliaryPositive.SeamRetiming
import ReflectedFineHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Clause `(L6) HaarGram` of `Statements/AuxiliarySplit.lean`

Proves `haarGram_proved : TargetReconstruction.Step05.HaarGram` directly from
`Step18Aux.Boundary.integral_reflected_split` and a general finite-sample
product-measure ("Monte Carlo") positivity transfer for bounded measurable kernels.
-/

namespace TargetAuxiliaryPositive
open Matrix Complex MeasureTheory Filter Paper Step18Aux.Boundary
open TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators Topology

noncomputable section

section MonteCarloKernel

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

private lemma measurePreserving_eval_pair {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    MeasurePreserving (fun z : Fin k → Z => (z i, z j))
      (Measure.pi fun _ : Fin k => μ) (μ.prod μ) := by
  let P : Fin k → Prop := fun m => m = i ∨ m = j
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Z) P)
      (Measure.pi fun _ : Fin k => μ)
      ((Measure.pi fun _ : {m : Fin k // P m} => μ).prod
        (Measure.pi fun _ : {m : Fin k // ¬ P m} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k => μ) P
  letI : IsProbabilityMeasure (Measure.pi fun _ : {m : Fin k // ¬ P m} => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {m : Fin k // P m} => μ).prod
        (Measure.pi fun _ : {m : Fin k // ¬ P m} => μ))
      (Measure.pi fun _ : {m : Fin k // P m} => μ) :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  let ePair : Bool ≃ {m : Fin k // P m} :=
    { toFun := fun b => if b then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      invFun := fun m => if m.1 = i then true else false
      left_inv := fun b => by cases b <;> simp [Ne.symm hij]
      right_inv := fun ⟨m, hm⟩ => by
        rcases hm with rfl | rfl
        · simp
        · simp [Ne.symm hij] }
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {m : Fin k // P m} => Z) ePair).symm
      (Measure.pi fun _ : {m : Fin k // P m} => μ)
      (Measure.pi fun _ : Bool => μ) :=
    (measurePreserving_piCongrLeft (fun _ : {m : Fin k // P m} => μ) ePair).symm _
  let eBool : (Bool → Z) ≃ᵐ Z × Z :=
    { toFun := fun f => (f true, f false)
      invFun := fun p b => if b then p.1 else p.2
      left_inv := fun f => by funext b; cases b <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl
      measurable_toFun := (measurable_pi_apply true).prodMk (measurable_pi_apply false)
      measurable_invFun := measurable_pi_lambda _ fun b => by
        cases b
        · exact measurable_snd
        · exact measurable_fst }
  have h4 : MeasurePreserving eBool (Measure.pi fun _ : Bool => μ) (μ.prod μ) := by
    refine ⟨eBool.measurable, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply eBool.measurable (hs.prod ht)]
    have hpre : eBool ⁻¹' (s ×ˢ t) = Set.univ.pi (fun b : Bool => if b then s else t) := by
      ext f
      change (f true ∈ s ∧ f false ∈ t) ↔ ∀ b : Bool, b ∈ Set.univ → f b ∈ if b then s else t
      constructor
      · intro ⟨h1, h2⟩ b _; cases b <;> simp [h1, h2]
      · intro h; exact ⟨by simpa using h true trivial, by simpa using h false trivial⟩
    rw [hpre, Measure.pi_pi]
    simp
  have hcomp : MeasurePreserving
      (eBool ∘ (MeasurableEquiv.piCongrLeft (fun _ : {m : Fin k // P m} => Z) ePair).symm ∘
        Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Z) P)
      (Measure.pi fun _ : Fin k => μ) (μ.prod μ) :=
    h4.comp (h3.comp (h2.comp h1))
  have hfun : (eBool ∘ (MeasurableEquiv.piCongrLeft (fun _ : {m : Fin k // P m} => Z) ePair).symm ∘
      Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => Z) P) =
      fun z : Fin k → Z => (z i, z j) := by
    funext z
    simp [eBool, ePair, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd,
      Equiv.piCongrLeft, Equiv.piEquivPiSubtypeProd]
  rwa [hfun] at hcomp

/-- If a bounded measurable kernel `K : Z × Z → ℂ` on a probability space `(Z, μ)` satisfies
`∑ i, ∑ j, K (z i, z j) ∈ ℝ≥0` for every finite sample `z : Fin k → Z`, then
`∫ x, ∫ y, K (x, y) ∂μ ∂μ ∈ ℝ≥0`. -/
theorem integral_nonneg_of_finite_gram (K : Z × Z → ℂ)
    (hKm : Measurable K) (hKb : ∃ B, ∀ p, ‖K p‖ ≤ B)
    (hpos : ∀ (k : ℕ) (z : Fin k → Z), ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, K (z i, z j) = (r : ℂ)) :
    ∃ r : ℝ, 0 ≤ r ∧ (∫ x, ∫ y, K (x, y) ∂μ ∂μ) = (r : ℂ) := by
  obtain ⟨B, hB⟩ := hKb
  have hK_int : Integrable K (μ.prod μ) :=
    Integrable.of_bound hKm.aestronglyMeasurable B (ae_of_all _ hB)
  have hdiag_int : Integrable (fun x => K (x, x)) μ :=
    Integrable.of_bound (hKm.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
      B (ae_of_all _ fun x => hB (x, x))
  let I : ℂ := ∫ p, K p ∂(μ.prod μ)
  let D : ℂ := ∫ x, K (x, x) ∂μ
  have hstep : ∀ n : ℕ,
      ∃ r : ℝ, 0 ≤ r ∧
        (((n + 1 : ℕ) : ℂ)⁻¹ * D + (1 - ((n + 1 : ℕ) : ℂ)⁻¹) * I) = (r : ℂ) := by
    intro n
    let k := n + 1
    let ν : Measure (Fin k → Z) := Measure.pi fun _ : Fin k => μ
    let S : (Fin k → Z) → ℂ := fun z => ∑ i : Fin k, ∑ j : Fin k, K (z i, z j)
    have hpair_int : ∀ i j : Fin k, Integrable (fun z => K (z i, z j)) ν := fun i j =>
      Integrable.of_bound
        (hKm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).aestronglyMeasurable
        B (ae_of_all _ fun z => hB (z i, z j))
    have hS_eval : ∫ z, S z ∂ν = (k : ℂ) * D + ((k : ℂ) * ((k : ℂ) - 1)) * I := by
      dsimp only [S]
      rw [integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hpair_int i j]
      have hinner : ∀ i : Fin k,
          (∫ z, ∑ j : Fin k, K (z i, z j) ∂ν) = D + ((k : ℂ) - 1) * I := by
        intro i
        rw [integral_finsetSum _ fun j _ => hpair_int i j]
        have hterm : ∀ j : Fin k, ∫ z, K (z i, z j) ∂ν = if j = i then D else I := by
          intro j
          by_cases hij : j = i
          · subst hij
            rw [if_pos rfl]
            have hmp := measurePreserving_eval (fun _ : Fin k => μ) j
            have hmeas : AEStronglyMeasurable (fun x => K (x, x)) (Measure.map (Function.eval j) ν) := by
              rw [hmp.map_eq]
              exact (hKm.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
            dsimp only [D]
            rw [← hmp.map_eq]
            exact (integral_map hmp.measurable.aemeasurable hmeas).symm
          · rw [if_neg hij]
            have hmp := measurePreserving_eval_pair μ i j (Ne.symm hij)
            have hmeas : AEStronglyMeasurable K (Measure.map (fun z : Fin k → Z => (z i, z j)) ν) := by
              rw [hmp.map_eq]
              exact hKm.aestronglyMeasurable
            dsimp only [I]
            rw [← hmp.map_eq]
            exact (integral_map hmp.measurable.aemeasurable hmeas).symm
        simp_rw [hterm]
        have hsum_ite : (∑ j : Fin k, if j = i then D else I) =
            D + ∑ j ∈ Finset.univ.erase i, I := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_neg (Finset.ne_of_mem_erase hj)]
        rw [hsum_ite, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          rw [Nat.cast_sub (Nat.succ_pos n), Nat.cast_one]
        rw [hcast]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hS_real : ∀ z, 0 ≤ (S z).re ∧ (S z).im = 0 := by
      intro z
      obtain ⟨r, hr, heq⟩ := hpos k z
      have hre : (S z).re = r := by dsimp only [S]; rw [heq]; simp
      have him : (S z).im = 0 := by dsimp only [S]; rw [heq]; simp
      exact ⟨hre ▸ hr, him⟩
    have hS_eq_re : S = fun z => ((S z).re : ℂ) := by
      funext z
      apply Complex.ext
      · simp
      · simp [(hS_real z).2]
    have hS_int_re : (∫ z, S z ∂ν) = ((∫ z, (S z).re ∂ν : ℝ) : ℂ) := by
      conv_lhs => rw [hS_eq_re]
      exact integral_ofReal
    have hre_nonneg : 0 ≤ ∫ z, (S z).re ∂ν :=
      integral_nonneg fun z => (hS_real z).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    refine ⟨((k : ℝ) ^ 2)⁻¹ * ∫ z, (S z).re ∂ν, by positivity, ?_⟩
    have hdiv : ((k : ℂ) ^ 2)⁻¹ * ∫ z, S z ∂ν =
        ((k : ℂ)⁻¹ * D + (1 - (k : ℂ)⁻¹) * I) := by
      rw [hS_eval]
      field_simp [hk_ne]
    rw [← hdiv, hS_int_re]
    push_cast
    rfl
  have htend_inv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
    simpa [Function.comp_def] using hc
  have htend : Tendsto
      (fun n : ℕ => (((n + 1 : ℕ) : ℂ)⁻¹ * D + (1 - ((n + 1 : ℕ) : ℂ)⁻¹) * I))
      atTop (𝓝 I) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ)⁻¹ * D) atTop (𝓝 (0 * D)) :=
      htend_inv.mul_const D
    have h2 : Tendsto (fun n : ℕ => (1 - ((n + 1 : ℕ) : ℂ)⁻¹) * I) atTop (𝓝 ((1 - 0) * I)) :=
      (tendsto_const_nhds.sub htend_inv).mul_const I
    simpa using h1.add h2
  have hC : IsClosed ((fun r : ℝ => (r : ℂ)) '' Set.Ici 0) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have hmem : I ∈ (fun r : ℝ => (r : ℂ)) '' Set.Ici 0 :=
    hC.mem_of_tendsto htend (Eventually.of_forall fun n => by
      obtain ⟨r, hr, heq⟩ := hstep n
      exact ⟨r, hr, heq.symm⟩)
  obtain ⟨r, hr, heq⟩ := hmem
  refine ⟨r, hr, ?_⟩
  rw [← integral_prod K hK_int]
  exact heq.symm

end MonteCarloKernel

section HaarGramProof

private lemma continuous_merge {N : ℕ+} {axis : Fin 4} :
    Continuous (fun p : BField N axis × PField N axis × MField N axis =>
      merge (axis := axis) p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun e => ?_
  cases he : linkTag axis e
  · simp_rw [merge_boundary _ _ _ _ he]
    exact (continuous_apply (⟨e, he⟩ : BLinks N axis)).comp continuous_fst
  · simp_rw [merge_plus _ _ _ _ he]
    exact (continuous_apply (⟨⟨e, by simp [he]⟩, he⟩ : PLinks N axis)).comp
      (continuous_fst.comp continuous_snd)
  · simp_rw [merge_minus _ _ _ _ he]
    exact (continuous_apply (⟨⟨e, by simp [he]⟩, by simp [he]⟩ : MLinks N axis)).comp
      (continuous_snd.comp continuous_snd)

private lemma continuous_reflectHalf {N : ℕ+} {axis : Fin 4} :
    Continuous (reflectHalf N axis) := by
  refine continuous_pi fun e => ?_
  simp_rw [reflectHalf_apply]
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

private lemma continuous_wilsonWeight {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    Continuous (wilsonWeight (N := N * 2) β c) := by
  have h := fun U => wilson_factor (N := N) 3 β c U
  rw [funext h]
  exact ((slabWeight_continuous 3 .boundary β hc).mul
    (slabWeight_continuous 3 .plus β hc)).mul (slabWeight_continuous 3 .minus β hc)

private lemma continuous_Wplus {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (G : BField N 3) : Continuous (Wplus (axis := 3) β c G) := by
  unfold Wplus
  refine (slabWeight_continuous (N := N) 3 .plus β hc).comp ?_
  exact continuous_merge.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

private lemma continuous_W0 {N : ℕ+} (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) :
    Continuous (W0 (N := N) (axis := 3) β c) := by
  unfold W0
  refine (slabWeight_continuous (N := N) 3 .boundary β hc).comp ?_
  exact continuous_merge.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))

/-- **(L6) `HaarGram`**: reflection positivity of the Haar-weighted gauge integral
follows from `integral_reflected_split` and finite-sample positivity on glued fibres. -/
theorem haarGram_proved : HaarGram := by
  intro N β c f hc hfm ⟨K, hK⟩ hglued
  have hw_cont : Continuous (wilsonWeight (N := N * 2) β c) := continuous_wilsonWeight β hc
  obtain ⟨Cw, hCw⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hw_cont.continuousOn
  have hCw_all : ∀ U : GaugeField (N * 2), ‖(wilsonWeight β c U : ℂ)‖ ≤ Cw := by
    intro U
    rw [Complex.norm_real]
    exact hCw U (Set.mem_univ U)
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw_all (fun _ => 1))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (fun _ => 1))
  have hf_int : Integrable (fun U => (wilsonWeight β c U : ℂ) * f U) (gaugeMeasure (N * 2)) :=
    Integrable.of_bound
      ((Complex.continuous_ofReal.comp hw_cont).measurable.mul hfm).aestronglyMeasurable
      (Cw * K)
      (ae_of_all _ fun U => by
        rw [norm_mul]
        exact mul_le_mul (hCw_all U) (hK U) (norm_nonneg _) hCw0)
  rw [integral_reflected_split 3 β hc f hf_int]
  have hinner_pos : ∀ G : BField N 3, ∃ r : ℝ, 0 ≤ r ∧
      (∫ x, ∫ y, (Wplus (axis := 3) β c G x : ℂ) * Wplus (axis := 3) β c G y *
        f (merge (axis := 3) G x (reflectHalf N 3 y)) ∂pHaar N 3 ∂pHaar N 3) = (r : ℂ) := by
    intro G
    let KG : PField N 3 × PField N 3 → ℂ := fun p =>
      (Wplus (axis := 3) β c G p.1 : ℂ) * Wplus (axis := 3) β c G p.2 *
        f (merge (axis := 3) G p.1 (reflectHalf N 3 p.2))
    have hWp_cont : Continuous (Wplus (axis := 3) β c G) := continuous_Wplus β hc G
    obtain ⟨Cp, hCp⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hWp_cont.continuousOn
    have hCp_all : ∀ x : PField N 3, ‖(Wplus (axis := 3) β c G x : ℂ)‖ ≤ Cp := by
      intro x
      rw [Complex.norm_real]
      exact hCp x (Set.mem_univ x)
    have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans (hCp_all (fun _ => 1))
    have hmerge_cont : Continuous (fun p : PField N 3 × PField N 3 =>
        merge (axis := 3) G p.1 (reflectHalf N 3 p.2)) :=
      continuous_merge.comp
        (continuous_const.prodMk (continuous_fst.prodMk (continuous_reflectHalf.comp continuous_snd)))
    have hKGm : Measurable KG :=
      (((Complex.continuous_ofReal.comp hWp_cont).measurable.comp measurable_fst).mul
        ((Complex.continuous_ofReal.comp hWp_cont).measurable.comp measurable_snd)).mul
        (hfm.comp hmerge_cont.measurable)
    have hKGb : ∃ B, ∀ p, ‖KG p‖ ≤ B := by
      refine ⟨Cp * Cp * K, fun ⟨x, y⟩ => ?_⟩
      dsimp only [KG]
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul (hCp_all x) (hCp_all y) (norm_nonneg _) hCp0)
        (hK _) (norm_nonneg _) (mul_nonneg hCp0 hCp0)
    have hKGpos : ∀ (k : ℕ) (z : Fin k → PField N 3),
        ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, KG (z i, z j) = (r : ℂ) := by
      intro k z
      let U : Fin k → Fin k → GaugeField (N * 2) :=
        fun i j => merge (axis := 3) G (z i) (reflectHalf N 3 (z j))
      let cfg : Fin k → GaugeField (N * 2) :=
        fun i => merge (axis := 3) G (z i) (reflectHalf N 3 (z i))
      let a : Fin k → ℝ := fun i => Wplus (axis := 3) β c G (z i)
      have hgl : Glued U cfg := by
        intro i j e he
        rw [pastLink_iff_allowed_minus] at he
        rw [mirrorLinks_eq_reflectGauge]
        change merge (axis := 3) G (z i) (reflectHalf N 3 (z j)) e =
            merge (axis := 3) G (z j) (reflectHalf N 3 (z j)) e ∧
          reflectGauge 3 (merge (axis := 3) G (z i) (reflectHalf N 3 (z j))) e =
            merge (axis := 3) G (z i) (reflectHalf N 3 (z i)) e
        rw [reflect_merge G (z i) (z j)]
        rcases he with hb | hm
        · rw [merge_boundary _ _ _ _ hb, merge_boundary _ _ _ _ hb,
            merge_boundary _ _ _ _ hb, merge_boundary _ _ _ _ hb]
          exact ⟨rfl, rfl⟩
        · rw [merge_minus _ _ _ _ hm, merge_minus _ _ _ _ hm,
            merge_minus _ _ _ _ hm, merge_minus _ _ _ _ hm]
          exact ⟨rfl, rfl⟩
      simpa only [KG, U, a, Complex.ofReal_mul] using hglued k U cfg a hgl
    exact integral_nonneg_of_finite_gram (pHaar N 3) KG hKGm hKGb hKGpos
  let F : BField N 3 → ℂ := fun G =>
    ∫ x, ∫ y, (W0 (axis := 3) β c G : ℂ) * Wplus (axis := 3) β c G x * Wplus (axis := 3) β c G y *
      f (merge (axis := 3) G x (reflectHalf N 3 y)) ∂pHaar N 3 ∂pHaar N 3
  have hF_pull : ∀ G : BField N 3, ∃ r : ℝ, 0 ≤ r ∧ F G = (r : ℂ) := by
    intro G
    obtain ⟨r, hr, heq⟩ := hinner_pos G
    refine ⟨W0 (axis := 3) β c G * r, mul_nonneg (W0_nonneg β c hc.nonneg G) hr, ?_⟩
    dsimp only [F]
    have hmul : ∀ x y,
        (W0 (axis := 3) β c G : ℂ) * Wplus (axis := 3) β c G x * Wplus (axis := 3) β c G y *
          f (merge (axis := 3) G x (reflectHalf N 3 y)) =
        (W0 (axis := 3) β c G : ℂ) *
          ((Wplus (axis := 3) β c G x : ℂ) * Wplus (axis := 3) β c G y *
            f (merge (axis := 3) G x (reflectHalf N 3 y))) := by
      intro x y; ring
    simp_rw [hmul, integral_const_mul]
    rw [heq]
    push_cast
    rfl
  have hF_re : ∀ G, 0 ≤ (F G).re ∧ (F G).im = 0 := by
    intro G
    obtain ⟨r, hr, heq⟩ := hF_pull G
    exact ⟨by rw [heq]; simpa using hr, by rw [heq]; simp⟩
  have hF_eq : F = fun G => ((F G).re : ℂ) := by
    funext G
    apply Complex.ext
    · simp
    · simp [(hF_re G).2]
  refine ⟨∫ G, (F G).re ∂bHaar N 3, integral_nonneg fun G => (hF_re G).1, ?_⟩
  change (∫ G, F G ∂bHaar N 3) = ((∫ G, (F G).re ∂bHaar N 3 : ℝ) : ℂ)
  conv_lhs => rw [hF_eq]
  exact integral_ofReal

end HaarGramProof

end
end TargetAuxiliaryPositive
