import Recon.Stmt.Closed
import LatticeDag.Neutral.Forms

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix Filter Topology GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.NeutralExp

namespace Recon.Closed

theorem base {T : Theory} (sp : LabelSpaces T) (ro : LabelRotations T) (fi : Fields T) (re : Relativity T) (inj : FieldInjective T) : Base T :=
  { sp, ro, fi with spectrum := re.spectrum, field_injective := inj }

theorem zeroTest : ZeroTest := by
  classical
  intro T sp ro fi re inj n ℓ
  obtain ⟨-, -, Φ, -, at0, z⟩ := forms (base sp ro fi re inj)
  haveI := sp.dim_finite n
  let f (p : T.U.smooth × T.U.smooth) : Module.Dual ℂ (T.dim n) :=
    { toFun := fun q => Φ q p.1 p.2, map_add' := fun q q' => by simp, map_smul' := fun r q => by simp }
  let L : Module.Dual ℂ (T.dim n) := ℓ ∘ₗ (T.dim n).subtype
  have hL : L ∈ Submodule.span ℂ (Set.range f) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (Set.range f)), Submodule.mem_dualAnnihilator]
    intro V hq
    have : (V : T.L) = 0 := z V fun l l' _ _ =>
      (Submodule.mem_dualCoannihilator _).mp hq (f (_, _)) (Submodule.subset_span ⟨_, rfl⟩)
    change ℓ V = 0
    rw [this, map_zero]
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  refine ⟨a.support, ∑ p ∈ a.support, ‖a p‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun V hV b e he hb => ?_⟩
  have val : ℓ V = ∑ p ∈ a.support, a p * f p ⟨V, hV⟩ := by
    have := congrArg (fun g : Module.Dual ℂ (T.dim n) => g ⟨V, hV⟩) ha
    simpa [Finsupp.sum, L, LinearMap.sum_apply] using this.symm
  rw [val, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto (at0 V e he p.2 p.1).norm (hb p hp)) (norm_nonneg _)

theorem dist_pair {t : ℝ} (t0 : 0 < t) : dist (pair t) (-pair t) = t ∧ ‖pair t‖ = t / 2 := by
  have n : ‖pair t‖ = t / 2 := by rw [pair, EuclideanSpace.norm_single, Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, n⟩
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, n, Real.norm_two]; ring

theorem variationSmall : VariationSmall := by
  intro T sp ro ch fi re q mu inj S
  have hφ := mu.φ_dim.1
  have pφ : T.par T.φ = T.φ := (mu.φ_scalar _).1
  obtain ⟨C, hC⟩ := S.remainder 1 _ hφ _ hφ
  refine ⟨S.δ, S.r₀ 1, S.δ_pos, S.r₀_pos 1, fun α ℓ => ?_⟩
  obtain ⟨F, K, K0, hF⟩ := zeroTest T sp ro fi re inj (S.order + 1) ℓ
  let n (v : T.U.smooth) : ℝ := ‖(T.U.energy S.weight v : T.H)‖
  let B (p : T.U.smooth × T.U.smooth) : ℝ := |C| * n p.1 * n (T.Qb α p.2) + |C| * n (T.Q α p.1) * n p.2
  have B0 (p) : 0 ≤ B p := by positivity
  refine ⟨K * ∑ p ∈ F, B p, fun t t0 tr => ?_⟩
  obtain ⟨d, np⟩ := dist_pair t0
  set D := S.D (pair t) (-pair t) T.φ T.φ with hD
  have Dm : D ∈ T.dim S.order := S.D_mem _ _ _ hφ _ hφ
  have pD : T.par D = D := by
    have := (Expand.par_cov S hφ hφ (pair t) (-pair t)).2
    rw [pφ] at this; exact this.symm
  have sh : (pair t, -pair t) ∈ Shape 1 (S.r₀ 1) := by
    refine ⟨fun h => ?_, ?_, ?_, ?_⟩
    · change pair t = -pair t at h
      rw [← h, dist_self] at d; exact t0.ne d
    · change dist (pair t) (-pair t) ≤ _; rwa [d]
    · change ‖pair t‖ ≤ 1 * dist (pair t) (-pair t); rw [d, np]; linarith
    · change ‖-pair t‖ ≤ 1 * dist (pair t) (-pair t); rw [d, norm_neg, np]; linarith
  have p0 : pair t 0 = 0 := by simp [pair]
  have tδ : 0 ≤ t ^ S.δ := Real.rpow_nonneg t0.le _
  obtain ⟨f, hf⟩ := exists_shrinks (pair t)
  obtain ⟨g, hg⟩ := exists_shrinks (-pair t)
  obtain ⟨e, he⟩ := exists_shrinks 0
  have key (s : ℝ) (s0 : 0 < s) : ‖ℓ (T.δb α D)‖ ≤ K * ((∑ p ∈ F, B p) * t ^ S.δ + s) := by
    refine hF _ ((ch.δ_dim α _ D Dm).2) _ e he fun p hp => ?_
    have a := hC _ _ sh p0 (by simp [p0]) f g e hf hg he (T.Qb α p.2) p.1 (s / 2) (by positivity)
    have b := hC _ _ sh p0 (by simp [p0]) f g e hf hg he p.2 (T.Q α p.1) (s / 2) (by positivity)
    filter_upwards [a, b] with j a b
    rw [d] at a b
    have cm (h) (u) : T.Qb α (T.field T.φ h u) = T.field T.φ h (T.Qb α u) := by
      have := congrArg (fun X : Module.End ℂ T.U.smooth => X u) (q.variation α T.φ h).2
      rw [pφ, mu.chiral α |>.1] at this
      simpa [sub_eq_zero] using this
    have cD (h) (u) : T.field (T.δb α D) h u = T.Qb α (T.field D h u) - T.field D h (T.Qb α u) := by
      have := congrArg (fun X : Module.End ℂ T.U.smooth => X u) (q.variation α D h).2
      rw [pD] at this
      exact this.symm
    have id : ⟪(p.1 : T.H), (T.field (T.δb α D) (e j) p.2 : T.H)⟫_ℂ =
        ⟪(p.1 : T.H), (T.field T.φ (f j) (T.field T.φ (g j) (T.Qb α p.2)) - S.c (pair t) (-pair t) T.φ T.φ • T.Qb α p.2
          - T.field D (e j) (T.Qb α p.2) : T.U.smooth)⟫_ℂ +
        ⟪(T.Q α p.1 : T.H), (T.field T.φ (f j) (T.field T.φ (g j) p.2) - S.c (pair t) (-pair t) T.φ T.φ • p.2
          - T.field D (e j) p.2 : T.U.smooth)⟫_ℂ := by
      rw [← neg_neg ⟪(T.Q α p.1 : T.H), _⟫_ℂ, ← q.charge_star, ← sub_eq_add_neg, ← inner_sub_right, ← Submodule.coe_sub, cD]
      congr 2
      simp only [map_sub, map_smul, cm]
      abel
    rw [id]
    refine (norm_add_le _ _).trans ((add_le_add a b).trans ?_)
    have le : B p ≤ ∑ p ∈ F, B p := Finset.single_le_sum (f := B) (fun p _ => B0 p) hp
    have c1 : C * t ^ S.δ * n p.1 * n (T.Qb α p.2) ≤ |C| * t ^ S.δ * n p.1 * n (T.Qb α p.2) := by gcongr; exact le_abs_self C
    have c2 : C * t ^ S.δ * n (T.Q α p.1) * n p.2 ≤ |C| * t ^ S.δ * n (T.Q α p.1) * n p.2 := by gcongr; exact le_abs_self C
    have := mul_le_mul_of_nonneg_right le tδ
    simp only [B, n] at this c1 c2 ⊢
    linarith
  refine le_of_forall_pos_le_add fun s s0 => (key (s / (K + 1)) (by positivity)).trans ?_
  rw [mul_add, ← mul_assoc]
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- `AverageSmall` from a projection that kills `nonscalar`. -/
theorem averageSmall_of {T : Theory} (ru : LabelRules T) {p : Module.End ℂ T.L}
    (hp : ∀ V (ℓ : T.L →ₗ[ℂ] ℂ), ℓ (p V) = UnitaryMean.m fun g => ℓ (T.rot g V))
    (h1 : ∀ g V, p (T.rot g V) = p V) (h2 : ∀ V, (∀ g, T.rot g V = V) → p V = V)
    (D A : ℝ → T.L) (δ r : ℝ) (inv : ∀ t g, T.rot g (A t) = A t) (df : ∀ t, 0 < t → D t - A t ∈ T.nonscalar)
    (sm : ∀ (α : Fin 2) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ C, ∀ t, 0 < t → t ≤ r → ‖ℓ (T.δb α (D t))‖ ≤ C * t ^ δ)
    (ℓ : T.L →ₗ[ℂ] ℂ) : ∃ C, ∀ t, 0 < t → t ≤ r → ‖ℓ (T.δb 0 (A t))‖ ≤ C * t ^ δ := by
  have ns : T.nonscalar ≤ LinearMap.ker p := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, W, rfl⟩
    simp [h1]
  have AD (t) (t0 : 0 < t) : A t = p (D t) := by
    have := LinearMap.mem_ker.mp (ns (df t t0))
    rw [map_sub, sub_eq_zero, h2 _ (inv t)] at this; exact this.symm
  let Ψ : T.L →ₗ[ℂ] T.L × T.L := (T.δb 0).prod (T.δb 1)
  let L : T.L →ₗ[ℂ] ℂ := ℓ ∘ₗ T.δb 0 ∘ₗ p
  have kr : LinearMap.ker Ψ ≤ LinearMap.ker L := by
    intro V hV
    obtain ⟨a, b⟩ : T.δb 0 V = 0 ∧ T.δb 1 V = 0 := by simpa [Ψ] using hV
    have z (g : SL2 × SL2) : T.δb 0 (T.rot g V) = 0 := by
      obtain ⟨A, B⟩ := g
      have e0 := ru.rot_δb A B 0 V
      have e1 := ru.rot_δb A B 1 V
      rw [a, map_zero, Fin.sum_univ_two] at e0
      rw [b, map_zero, Fin.sum_univ_two] at e1
      have dt := B⁻¹.2
      rw [Matrix.det_fin_two] at dt
      have : ((B⁻¹).1 0 0 * (B⁻¹).1 1 1 - (B⁻¹).1 0 1 * (B⁻¹).1 1 0) • T.δb 0 (T.rot (A, B) V) = 0 := by
        linear_combination (norm := module) -((B⁻¹).1 1 1 • e0) + (B⁻¹).1 0 1 • e1
      rwa [dt, one_smul] at this
    change (ℓ ∘ₗ T.δb 0) (p V) = 0
    rw [hp]
    simp only [LinearMap.comp_apply, z, map_zero, UnitaryMean.m_const]
  obtain ⟨μ, hμ⟩ : ∃ μ : T.L × T.L →ₗ[ℂ] ℂ, μ ∘ₗ Ψ = L := by
    have : L ∈ LinearMap.range Ψ.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun V hV => kr hV
    exact this
  obtain ⟨C₀, h₀⟩ := sm 0 (μ ∘ₗ LinearMap.inl ℂ _ _)
  obtain ⟨C₁, h₁⟩ := sm 1 (μ ∘ₗ LinearMap.inr ℂ _ _)
  refine ⟨C₀ + C₁, fun t t0 tr => ?_⟩
  have e : ℓ (T.δb 0 (A t)) = (μ ∘ₗ LinearMap.inl ℂ _ _) (T.δb 0 (D t)) + (μ ∘ₗ LinearMap.inr ℂ _ _) (T.δb 1 (D t)) := by
    rw [AD t t0]
    have := congrArg (fun X : T.L →ₗ[ℂ] ℂ => X (D t)) hμ
    refine this.symm.trans ?_
    simp only [LinearMap.comp_apply, ← map_add]
    congr 1
    simp [Ψ]
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₀ t t0 tr) (h₁ t t0 tr))

end Recon.Closed


#print axioms Recon.Closed.variationSmall
