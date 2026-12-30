import GoT.Compat
import GoT.Core

/-!
# Sanity checks for `SYM`

Proved here: facts that exclude the free gluon-gluino multiplet, a constant `φ`, and a decoupled
field that the stress tensor does not move; and that `MassGap` passes to tensor factors.
Only stated here: `GaplessFactorExcluded` and `GaplessExcluded`. They follow from `GapOfTheory`
(`excluded_of_gap`, `gapless_of_gap`), but no independent proof is given.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix

namespace GoT

variable {T : Theory}

/-! ## The free gluon and gluino -/

/-- The conservation law `ε^{α̇β̇} Q̄_α̇ R_{ββ̇} = 0` of the current multiplet of a classically
scale invariant theory without anomaly. The current multiplet of free SU(2) gluons and gluinos
satisfies it. [MG README, proof of Proposition 1, for the free U(1) multiplet] -/
def Superconformal (T : Theory) : Prop :=
  ∀ β, T.δb 0 (T.bi T.R β 1) - T.δb 1 (T.bi T.R β 0) = 0

/-- The spinor trace of `Q̄R` is `(2/3) r̄ Λ`, up to the sign of the frame. -/
theorem Core.anomaly (h : Core T) (β : Fin 2) :
    T.δb 0 (T.bi T.R β 1) - T.δb 1 (T.bi T.R β 0) = (-(2 * T.rb / 3)) • T.lam β := by
  have t := h.Jb_trace 0 β 1
  rw [h.δbR, h.δbR]
  simp only [epsd, eps] at t ⊢
  norm_num at t ⊢
  linear_combination (norm := module) -t

theorem SYM.anomaly (h : SYM T) (β : Fin 2) :
    T.δb 0 (T.bi T.R β 1) - T.δb 1 (T.bi T.R β 0) = (-(2 * T.rb / 3)) • T.lam β :=
  h.core.anomaly β

/-- Free gluons and gluinos with their own current multiplet do not satisfy `SYM`. -/
theorem superconformal_not_SYM (c : Superconformal T) : ¬ SYM T := fun h => by
  have z (β) : T.lam β = 0 := by
    have e := h.anomaly β
    rw [c β] at e
    refine (smul_eq_zero.mp e.symm).resolve_left ?_
    simpa using h.rb_ne
  exact h.F_ne (by simp [Theory.F, z])

/-- `φ` is not a number. This closes the choice "`φ` constant", which satisfies the ring relation
and has a nonzero expectation. -/
theorem Core.phi_not_constant (h : Core T) :
    ¬ ∃ v : ℂ, ∀ f : Test, HasCompactSupport f →
      T.field T.φ f = (v * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) := by
  rintro ⟨v, e⟩
  have p : T.par T.φ = T.φ := (h.φ_scalar _).1
  have z (α) : T.lam α = 0 := by
    refine h.field_injective _ fun f hf => ?_
    rw [Theory.lam, ← (h.variation α T.φ f).1, p, e f hf]
    simp
  exact h.F_ne (by simp [Theory.F, z])

theorem SYM.phi_not_constant (h : SYM T) :
    ¬ ∃ v : ℂ, ∀ f : Test, HasCompactSupport f →
      T.field T.φ f = (v * ∫ x, f x) • (1 : Module.End ℂ T.U.smooth) :=
  h.core.phi_not_constant

/-- The one-dimensional state space does not satisfy `SYM`, so a gap is a statement about actual
excitations. -/
theorem SYM.nontrivial (h : SYM T) : ¬ ∀ w : T.U.smooth, ∃ c : ℂ, w = c • T.Ω := fun t => by
  obtain ⟨v, -, e⟩ := h.condensate
  refine h.phi_not_constant ⟨v, fun f _ => LinearMap.ext fun w => ?_⟩
  obtain ⟨c, rfl⟩ := t w
  obtain ⟨b, hb⟩ := t (T.field T.φ f T.Ω)
  have k := e f
  rw [hb, Submodule.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, h.vacuum_norm] at k
  have k' : b = v * ∫ x, f x := by simpa using k
  rw [map_smul, hb, k']
  simp [smul_smul]

/-- There are states orthogonal to the vacuum with arbitrarily small energy. -/
def Gapless (T : Theory) : Prop :=
  ∀ e > 0, ∃ v : T.U.smooth, ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0 ∧
    (⟪(v : T.H), (T.U.P 0 v : T.H)⟫_ℂ).re < e * ‖(v : T.H)‖ ^ 2

/-- STATED, NOT PROVED. A theory with states of arbitrarily small energy is not a `SYM`, whatever
fields are named as its multiplet. Free gluons and gluinos are the case of interest. -/
def GaplessExcluded : Prop := ∀ T : Theory, Gapless T → ¬ SYM T

theorem gapless_of_gap (h : GapOfTheory) : GaplessExcluded := fun T g s => by
  obtain ⟨d, d0, -, e⟩ := h T s
  obtain ⟨v, o, l⟩ := g d d0
  exact absurd (e v o) (not_le.mpr l)

/-! ## The descendant is the right one -/

/-- With the supersymmetry algebra on labels, the clauses on the multiplet give
`Q̄_- 𝖺_β = ∂_{β+} φ`. This tests the signs and factors in `desc`, `δbR` and `Jb_trace`. -/
theorem Core.desc_descends (h : Core T)
    (anti : ∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0)
    (mixed : ∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V) (β : Fin 2) :
    T.δb 0 (T.desc β) = T.dd β 1 T.φ := by
  have a0 : (T.a : ℂ) ≠ 0 := by exact_mod_cast h.a_pos.ne'
  have r0 := h.rb_ne
  have sq (V) : T.δb 1 (T.δb 1 V) = 0 := by
    have := anti 1 1 V
    rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at this
  have m : T.δb 1 (T.lam β) = (T.a : ℂ) • T.dd β 1 T.φ := by
    have := mixed β 1 T.φ
    rwa [(h.chiral 1).1, map_zero, zero_add] at this
  have e1 := congrArg (T.δb 0) (h.δbR 1 β 1)
  have e2 := congrArg (T.δb 1) (h.δbR 0 β 1)
  have e3 := congrArg (T.δb 1) (h.δbR 1 β 0)
  have e4 := congrArg (T.δb 1) (h.Jb_trace 0 β 1)
  have e5 := anti 0 1 (T.bi T.R β 1)
  simp only [epsd, eps, map_add, map_sub, map_neg, map_smul, sq] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  rw [m] at e2 e3 e4
  have key : T.δb 0 (T.bi (fun μ => T.Jb μ 1) β 1) =
      (-(2 * T.rb / 3 * T.a)) • T.dd β 1 T.φ := by
    linear_combination (norm := module) e1 - e5 + e2 - e3 - e4
  rw [Theory.desc, map_smul, key, smul_smul]
  have : 3 / (2 * T.rb * T.a * epsd 0 1) * -(2 * T.rb / 3 * T.a) = 1 := by
    simp only [epsd, eps]
    norm_num
    field_simp <;> ring
  rw [this, one_smul]

theorem SYM.desc_descends (h : SYM T)
    (anti : ∀ α β V, T.δb α (T.δb β V) + T.δb β (T.δb α V) = 0)
    (mixed : ∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V) (β : Fin 2) :
    T.δb 0 (T.desc β) = T.dd β 1 T.φ :=
  h.core.desc_descends anti mixed β

/-! ## A decoupled field -/

/-- Localized charge densities exist for all radii. -/
theorem exists_profile (r : ℝ) (hr : 0 < r) : ∃ f : Test, ChargeProfile 1 r f := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let c : ContDiffBump (0 : ℝ) := ⟨r ^ 2, r ^ 2 + 1, by positivity, by linarith⟩
  let η : ℝ → ℝ := b.normed MeasureTheory.volume
  let q : (Fin 3 → ℝ) → ℝ := fun y => ∑ k, y k ^ 2
  let g : E4 → ℂ := fun x => ((η (x 0) * c (q fun k => x k.succ) : ℝ) : ℂ)
  have co (i : Fin 4) : ContDiff ℝ ∞ fun x : E4 => x i :=
    (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contDiff
  have gs : ContDiff ℝ ∞ g := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    refine (b.contDiff_normed.comp (co 0)).mul (c.contDiff.comp ?_)
    exact ContDiff.sum fun k _ => (co k.succ).pow 2
  have gc : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E4) (√(1 + (r ^ 2 + 1)))) fun x hx => ?_
    have h1 : η (x 0) ≠ 0 := fun h => hx (by simp [g, h])
    have h2 : c (q fun k => x k.succ) ≠ 0 := fun h => hx (by simp [g, h])
    have k1 : x 0 ∈ Metric.ball (0 : ℝ) 1 := by
      have : x 0 ∈ Function.support η := h1
      rwa [b.support_normed_eq] at this
    have k2 : (q fun k => x k.succ) ∈ Metric.ball (0 : ℝ) (r ^ 2 + 1) := by
      have : (q fun k => x k.succ) ∈ Function.support c := h2
      rwa [c.support_eq] at this
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at k1 k2
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_succ]
    have s1 : ‖x 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 0)]
    have s2 : ∑ k : Fin 3, ‖x k.succ‖ ^ 2 ≤ r ^ 2 + 1 := by
      simp only [Real.norm_eq_abs, sq_abs]
      exact (le_abs_self _).trans k2.le
    linarith
  refine ⟨gc.toSchwartzMap gs, gc, η, fun y => c (q y), fun x => rfl, ?_, b.integral_normed, ?_⟩
  · rw [b.tsupport_normed_eq]
    intro t ht
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
    exact abs_le.mp ht
  · intro y hy
    refine c.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    exact hy

/-- A field that commutes with the energy-momentum tensor commutes with `H` and `P`: it does not
move. So the photon field of `SYM ⊗ photon` forbids to use the SYM part of the stress alone. -/
theorem SYM.decoupled_static (h : SYM T) (V : T.L)
    (free : ∀ ν (f g : Test), T.field (T.momentumDensity ν) f * T.field V g =
      T.field V g * T.field (T.momentumDensity ν) f) (g : Test) {ρ : ℝ} (hg : InDiamond ρ g)
    (ν : Fin 4) : T.U.P ν * T.field V g = T.field V g * T.U.P ν := by
  obtain ⟨f, hf⟩ := exists_profile (|2 * ρ + 1| + 1) (by positivity)
  have := h.stress_charge ν V g f ρ 1 _ hg (by linarith [le_abs_self (2 * ρ + 1)]) hf
  rw [free, sub_self] at this
  exact (sub_eq_zero.mp this.symm)

/-! ## Tensor products -/

/-- `T` is the tensor product of `T₁` and `T₂` as a Hilbert space with vacuum and translations.
Nothing is asked of its fields, charges and currents, so they may be chosen in any way. -/
def IsTensor (T T₁ T₂ : Theory) : Prop :=
  ∃ m : T₁.H →ₗ[ℂ] T₂.H →ₗ[ℂ] T.H,
    (∀ a a' b b', ⟪m a b, m a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ) ∧
    Dense (Submodule.span ℂ {v | ∃ a b, v = m a b} : Set T.H) ∧
    m T₁.Ω T₂.Ω = T.Ω ∧ ∀ x a b, T.U.trans x (m a b) = m (T₁.U.trans x a) (T₂.U.trans x b)

/-- STATED, NOT PROVED. The tensor product of a `SYM` with any theory without a gap, for example
free photons and photinos, does not satisfy `SYM`, for any choice of fields and currents. -/
def GaplessFactorExcluded : Prop :=
  ∀ T T₁ T₂ : Theory, IsTensor T T₁ T₂ → SYM T₁ → ¬ MassGap T₂ → ¬ SYM T

/-- A gap of the product is a gap of the factor. -/
theorem MassGap.factor {T T₁ T₂ : Theory} (t : IsTensor T T₁ T₂) (h₁ : SYM T₁) (g : MassGap T) :
    MassGap T₂ := by
  obtain ⟨m, inn, -, vac, tr⟩ := t
  obtain ⟨d, d0, sp, en⟩ := g
  let j : T₂.H →ₗᵢ[ℂ] T.H := (m T₁.Ω).isometryOfInner fun b b' => by
    rw [inn, inner_self_eq_norm_sq_to_K, h₁.vacuum_norm]
    simp
  have jt (x) (b) : T.U.trans x (j b) = j (T₂.U.trans x b) := by
    change T.U.trans x (m _ b) = m _ _
    rw [tr, h₁.vacuum_trans]
  refine ⟨d, d0, fun f hf v => ?_, fun v hv => ?_⟩
  · have := sp f hf (j v)
    have i : MeasureTheory.Integrable (fun x => f x • T₂.U.trans x v) :=
      (f.integrable (μ := MeasureTheory.volume)).smul_bdd ‖v‖
        (T₂.U.trans_continuous v).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simp)
    have e := j.toContinuousLinearMap.integral_comp_comm i
    apply j.injective
    rw [map_zero, ← this]
    simp only [jt]
    refine e.symm.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    exact j.map_smul _ _
  · have js : ContDiff ℝ ∞ fun x => T.U.trans x (j v) := by
      simp only [jt]
      exact (j.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
        (show ContDiff ℝ ∞ fun x => T₂.U.trans x v from v.2)
    have o : ⟪(T.Ω : T.H), j v⟫_ℂ = 0 := by
      rw [← vac]
      change ⟪m _ _, m _ _⟫_ℂ = 0
      rw [inn, hv, mul_zero]
    have := en ⟨j v, js⟩ o
    have p : ((T.U.P 0 ⟨j v, js⟩ : T.U.smooth) : T.H) = j (T₂.U.P 0 v) := by
      have dv := (ContDiff.differentiable
        (show ContDiff ℝ ∞ fun x => T₂.U.trans x v from v.2) (by simp)).differentiableAt
        (x := (0 : E4))
      have q := ((j.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp (0 : E4)
        dv.hasFDerivAt).fderiv
      have q' : fderiv ℝ (fun x => T.U.trans x (j v)) 0 (EuclideanSpace.single 0 1) =
          j (fderiv ℝ (fun x => T₂.U.trans x v) 0 (EuclideanSpace.single 0 1)) := by
        simp only [jt]
        exact congrArg (fun L : E4 →L[ℝ] T.H => L (EuclideanSpace.single 0 1)) q
      change (if (0 : Fin 4) = 0 then -I else I) •
        fderiv ℝ (fun x => T.U.trans x (j v)) 0 (EuclideanSpace.single 0 1) = _
      rw [q', ← map_smul]
      rfl
    simp only [p, j.norm_map, j.inner_map_map] at this
    exact this

/-- `GapOfTheory` implies the statement on tensor products. -/
theorem excluded_of_gap (h : GapOfTheory) : GaplessFactorExcluded :=
  fun _ _ _ t h₁ n s => n ((h _ s).factor t h₁)

end GoT
