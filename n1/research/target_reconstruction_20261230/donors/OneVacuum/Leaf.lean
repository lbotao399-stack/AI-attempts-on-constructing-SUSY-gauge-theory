import LatticeDag.SectorNodes
import OneVacuum.Gram
import OneVacuum.Mean

/-! # The leaf `SectorVacuum`: almost every sector has one vacuum

`P` is the projection on the translation-invariant vectors of the mixture, `P_a` the one of the sector `a`, and `X_a` is the vector of a
combination `X` of words in the sector `a`.
1. `∫ ‖P_a X_a‖² dμ = ‖P X‖²` (`proj_average`): the mean ergodic theorem with test functions that do not depend on the sector.
2. `‖P X‖² ≤ ∫ |⟨Ω_a, X_a⟩|² dμ` (`proj_le`): `P X` lies in the closed span of the vectors `R E Ω`, by `Central.total`.
3. `|⟨Ω_a, X_a⟩| ≤ ‖P_a X_a‖`. So there is equality for almost every `a`, and `P_a X_a = ⟨Ω_a, X_a⟩ Ω_a`. Countably many words are dense. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology ENNReal

open MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace OneVacuum

variable {T : Theory} {C : Central T} {F : C.Λ → Sector T}

/-- The sectors as a decomposition. -/
@[reducible] def dec (C : Central T) (F : C.Λ → Sector T) : Decomposition T := { Λ := C.Λ, μ := C.μ, prob := C.prob, F := F }

theorem averages (h : FibreLaws C F) : Averages (dec C F) := fun l hl => by
  obtain ⟨i, e⟩ := h.value l hl
  have := e Set.univ MeasurableSet.univ
  rw [setIntegral_univ, C.univ] at this
  exact ⟨i, this⟩

section

variable (hT : Fields T) (h : FibreLaws C F) (hF : ∀ᵐ a ∂C.μ, Fields (F a).theory) {X : Combo T} (hX : X ∈ cpt T)

include hT h hF hX

/-- Step 1. -/
theorem proj_average : Integrable (fun a => ‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2) C.μ ∧
    ∫ a, ‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 ∂C.μ = ‖proj T.U (vec (whole T) X : T.H)‖ ^ 2 := by
  obtain ⟨w⟩ := exists_weight
  have av := averages h
  have sq := (average_sq (D := dec C F) hT av hF hX).1
  have sm (k) : Integrable (fun a => ⟪(vec (F a) X : (F a).H), Band.smear (F a).U (pow w k) (vec (F a) X)⟫_ℂ) C.μ ∧
      ∫ a, ⟪(vec (F a) X : (F a).H), Band.smear (F a).U (pow w k) (vec (F a) X)⟫_ℂ ∂C.μ =
        ⟪(vec (whole T) X : T.H), Band.smear T.U (pow w k) (vec (whole T) X : T.H)⟫_ℂ :=
    average_smear (D := dec C F) hT av hF hX (pow w k)
  let u : ℕ → C.Λ → ℂ := fun n a => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, ⟪(vec (F a) X : (F a).H), Band.smear (F a).U (pow w k) (vec (F a) X)⟫_ℂ
  have lim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) (v : H) :
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, ⟪v, Band.smear U (pow w k) v⟫_ℂ) atTop (𝓝 ((‖proj U v‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← inner_proj]
    refine (((innerSL ℂ v).continuous.tendsto _).comp (mean w U v)).congr fun n => ?_
    simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right, inner_sum]
  have iu (n) : Integrable (u n) C.μ := (integrable_finsetSum _ fun k _ => (sm k).1).const_mul _
  have bd (n) (a) : ‖u n a‖ ≤ ‖(vec (F a) X : (F a).H)‖ ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · simp [u]
    · rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast n0)]
      refine (norm_sum_le_of_le _ fun k _ => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (smear_pow_norm w (F a).U k _) (norm_nonneg _))).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← _root_.sq]
  have ptw (a) : Tendsto (fun n => u n a) atTop (𝓝 ((‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 : ℝ) : ℂ)) := lim (F a).U _
  have t := tendsto_integral_of_dominated_convergence _ (fun n => (iu n).aestronglyMeasurable) sq
    (fun n => Eventually.of_forall (bd n)) (Eventually.of_forall ptw)
  have e (n) : ∫ a, u n a ∂C.μ = (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, ⟪(vec (whole T) X : T.H), Band.smear T.U (pow w k) (vec (whole T) X : T.H)⟫_ℂ := by
    simp only [u]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (sm k).1]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (sm k).2
  have := tendsto_nhds_unique t ((lim T.U (vec (whole T) X : T.H)).congr fun n => (e n).symm)
  rw [integral_complex_ofReal] at this
  refine ⟨?_, by exact_mod_cast this⟩
  have m : AEStronglyMeasurable (fun a => ((‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 : ℝ) : ℂ)) C.μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (iu n).aestronglyMeasurable) (Eventually.of_forall ptw)
  have : Integrable (fun a => ((‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 : ℝ) : ℂ)) C.μ :=
    sq.mono' m (Eventually.of_forall fun a => le_of_tendsto (ptw a).norm (Eventually.of_forall fun n => bd n a))
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using this.re

/-- The component of the vacuum. -/
theorem comp_mem : MemLp (fun a => ⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ) 2 C.μ := by
  have hO : (Finsupp.single [] 1 : Combo T) ∈ cpt T := Finsupp.single_mem_supported ℂ _ (by simp)
  have v (a) : (vec (F a) (Finsupp.single [] 1) : (F a).H) = (F a).Ω := by rw [vec_single, one_smul]; rfl
  have m := (average (D := dec C F) hT (averages h) hF hX hO).1.aestronglyMeasurable
  simp only [v] at m
  refine (memLp_two_iff_integrable_sq_norm m).mpr ((average_sq (D := dec C F) hT (averages h) hF hX).1.mono' (m.norm.pow 2) ?_)
  filter_upwards [hF] with a fa
  rw [Real.norm_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans (le_of_eq ?_)) 2
  rw [show ‖((F a).Ω : (F a).H)‖ = 1 from fa.vacuum_norm, one_mul]

omit hT hF in
/-- The part over `E`. -/
theorem comp_part {E : Set C.Λ} (hE : MeasurableSet E) :
    ⟪(C.R E T.Ω : T.H), (vec (whole T) X : T.H)⟫_ℂ = ∫ a in E, ⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ ∂C.μ := by
  have e (G : Sector T) (w : G.H) : ⟪w, (vec G X : G.H)⟫_ℂ = ∑ l ∈ X.support, X l * ⟪w, (word G l : G.H)⟫_ℂ := by
    rw [vec, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, inner_sum]
    simp only [Submodule.coe_smul, inner_smul_right]
  rw [e (whole T)]
  simp only [e]
  have i : ∀ l ∈ X.support, Integrable (fun a => X l * ⟪((F a).Ω : (F a).H), (word (F a) l : (F a).H)⟫_ℂ) (C.μ.restrict E) :=
    fun l hl => ((h.value l (hX hl)).1.const_mul _).integrableOn
  rw [integral_finsetSum _ i]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_const_mul, ← C.symm E hE]
  exact congrArg _ ((h.value l (hX hl)).2 E hE).symm

/-- Step 2. -/
theorem proj_le : ‖proj T.U (vec (whole T) X : T.H)‖ ^ 2 ≤ ∫ a, ‖⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ‖ ^ 2 ∂C.μ := by
  haveI := C.prob
  have m := comp_mem hT h hF hX
  let q := m.toLp
  let u : {E : Set C.Λ // MeasurableSet E} → T.H := fun E => C.R E.1 T.Ω
  let s : {E : Set C.Λ // MeasurableSet E} → Lp ℂ 2 C.μ := fun E => indicatorConstLp 2 E.2 (measure_ne_top C.μ _) (1 : ℂ)
  have g (i j) : ⟪u i, u j⟫_ℂ = ⟪s i, s j⟫_ℂ := by
    rw [L2.inner_indicatorConstLp_one, ← C.symm i.1 i.2, C.mul i.1 j.1 i.2 j.2, C.vacuum _ (i.2.inter j.2),
      setIntegral_congr_ae i.2 (g := j.1.indicator fun _ => (1 : ℂ)) (indicatorConstLp_coeFn.mono fun a ha _ => ha),
      setIntegral_indicator j.2, setIntegral_const]
    simp [Measure.real]
  have hq (i) : ⟪u i, (vec (whole T) X : T.H)⟫_ℂ = ⟪s i, q⟫_ℂ := by
    rw [L2.inner_indicatorConstLp_one, comp_part h hX i.2]
    exact setIntegral_congr_ae i.2 (m.coeFn_toLp.mono fun a ha _ => ha.symm)
  have mem : proj T.U (vec (whole T) X : T.H) ∈ closure (Submodule.span ℂ (Set.range u) : Set T.H) := by
    have r : {w | ∃ E, MeasurableSet E ∧ w = C.R E T.Ω} = Set.range u := by
      ext w
      exact ⟨fun ⟨E, hE, e⟩ => ⟨⟨E, hE⟩, e.symm⟩, fun ⟨E, e⟩ => ⟨E.1, E.2, e.symm⟩⟩
    rw [← r]
    exact C.total _ (proj_fixed T.U _)
  have le := gram g hq mem
  rw [← inner_fixed T.U (proj_fixed T.U _), inner_self_eq_norm_sq_to_K] at le
  have nq : ‖q‖ ^ 2 = ∫ a, ‖⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ‖ ^ 2 ∂C.μ := by
    have a : ⟪q, q⟫_ℂ = ((‖q‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [L2.inner_def] at a
    have b : ∫ a, ⟪q a, q a⟫_ℂ ∂C.μ = ∫ a, ((‖⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂C.μ := by
      refine integral_congr_ae (m.coeFn_toLp.mono fun a ha => ?_)
      change ⟪q a, q a⟫_ℂ = _
      rw [show q a = _ from ha, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [b, integral_complex_ofReal] at a
    exact_mod_cast a.symm
  rw [← nq]
  set p := ‖proj T.U (vec (whole T) X : T.H)‖
  have le' : p ^ 2 ≤ p * ‖q‖ := by simpa using le
  have p0 : 0 ≤ p := norm_nonneg _
  have q0 : 0 ≤ ‖q‖ := norm_nonneg _
  nlinarith [sq_nonneg (p - ‖q‖)]

/-- Step 3. -/
theorem proj_vec : ∀ᵐ a ∂C.μ, proj (F a).U (vec (F a) X : (F a).H) = ⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ • ((F a).Ω : (F a).H) := by
  obtain ⟨i, e⟩ := proj_average hT h hF hX
  have j := (comp_mem hT h hF hX).integrable_norm_pow two_ne_zero
  have s {a} (fa : Fields (F a).theory) : ‖proj (F a).U (vec (F a) X : (F a).H) -
      ⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ • ((F a).Ω : (F a).H)‖ ^ 2 =
      ‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 - ‖⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ‖ ^ 2 := by
    have n : ‖((F a).Ω : (F a).H)‖ = 1 := fa.vacuum_norm
    have k := inner_fixed (F a).U (u := (F a).Ω) fa.vacuum_trans (vec (F a) X : (F a).H)
    rw [@norm_sub_sq ℂ, inner_smul_right, ← inner_conj_symm (proj _ _), k, norm_smul, n, mul_one, RCLike.mul_conj]
    norm_cast
    ring
  have nn : 0 ≤ᵐ[C.μ] fun a => ‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 - ‖⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ‖ ^ 2 := by
    filter_upwards [hF] with a fa
    change 0 ≤ _
    rw [← s fa]; positivity
  have z : ∫ a, (‖proj (F a).U (vec (F a) X : (F a).H)‖ ^ 2 - ‖⟪((F a).Ω : (F a).H), (vec (F a) X : (F a).H)⟫_ℂ‖ ^ 2) ∂C.μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    rw [integral_sub i j, e]
    exact sub_nonpos.mpr (proj_le hT h hF hX)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nn (i.sub j)).mp z, hF] with a za fa
  have := (s fa).trans za
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

end

/-- **The leaf.** -/
theorem sectorVacuum : SectorVacuum := by
  intro T hL hT _ C F h hF
  obtain ⟨A, cA, hA, dA⟩ := countableWords T hL
  have := cA.to_subtype
  have hF' := hF.mono fun a h => h.1
  have all := ae_all_iff.mpr fun X : A => proj_vec hT h hF' (hA X.2)
  filter_upwards [all, hF'] with a p fa v fix
  have cl : IsClosed {v : (F a).H | proj (F a).U v = ⟪((F a).Ω : (F a).H), v⟫_ℂ • ((F a).Ω : (F a).H)} :=
    isClosed_eq (proj_continuous _) (by fun_prop)
  have s (w : (F a).U.smooth) : (w : (F a).H) ∈ {v : (F a).H | proj (F a).U v = ⟪((F a).Ω : (F a).H), v⟫_ℂ • ((F a).Ω : (F a).H)} := by
    rw [← cl.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε ε0 => ?_
    obtain ⟨X, hX, e⟩ := dA (F a) fa w 0 ε ε0
    rw [Point.energy_zero, Submodule.coe_sub, ← dist_eq_norm] at e
    exact ⟨_, p ⟨X, hX⟩, e⟩
  have := s ⟨v, fixed_smooth (T := (F a).theory) fix⟩
  change proj (F a).U v = _ at this
  rw [proj_self (F a).U fix] at this
  exact Submodule.mem_span_singleton.mpr ⟨_, this.symm⟩

end OneVacuum
