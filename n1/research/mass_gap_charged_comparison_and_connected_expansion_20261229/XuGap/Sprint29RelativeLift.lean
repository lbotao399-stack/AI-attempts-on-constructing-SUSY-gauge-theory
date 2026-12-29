import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A localized lift from a relative near-kernel to an ordinary kernel

Extend finite maps by zero in centered boxes. The domain E is the plus space,
F the full spin space (real scalars suffice by restriction). The free column
and the displaced column have the same exterior and the same input vector.
Only the right-localized inverse must converge in operator norm. No uniform
bound on the inverse itself, no unique limiting field and no positive absolute
spectral gap are required. The accompanying proof identifies the data for
the identity-exterior, smooth-comparison stationary plane of Bands and Sparse.
-/

noncomputable section

open Filter Topology

namespace XuGap.Sprint29

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The back map is a partial inverse of the base. The difference factors
through the same base column and an output weight. The core absorbs the
localized input inverse. The identities hold also outside the embedded box. -/
structure Box (C : ℝ) where
  base : E →L[ℝ] F
  target : E →L[ℝ] F
  back : F →L[ℝ] E
  weight : F →L[ℝ] F
  core : F →L[ℝ] F
  retract : ∀ x, base (back (base x)) = base x
  split : ∀ x, base x - target x = weight (core (base x))
  base_le : ∀ x, ‖base x‖ ≤ ‖x‖
  target_le : ∀ x, ‖target x‖ ≤ ‖x‖
  range_le : ∀ y, ‖base (back y)‖ ≤ ‖y‖
  weight_le : ∀ y, ‖weight y‖ ≤ ‖y‖
  core_le : ∀ y, ‖core y‖ ≤ C * ‖y‖

variable {E F} {C : ℝ}

namespace Box

variable (b : Box E F C)

/-- Localize before applying the possibly large partial inverse. -/
def lift : F →L[ℝ] E := b.back.comp b.weight

def corrected (x : E) : E := b.lift (b.core (b.base x))

theorem base_error (x : E) :
    b.base (x - b.corrected x) = b.base (b.back (b.target x)) := by
  change b.base (x - b.back (b.weight (b.core (b.base x)))) = _
  rw [← b.split, map_sub, map_sub, map_sub, b.retract, sub_sub_cancel]

/-- A small target column gives a nonvanishing lift in the original norm. -/
theorem survives (x : E) :
    ‖b.base x‖ ≤ ‖b.corrected x‖ + ‖b.target x‖ := by
  have h : ‖b.base x - b.base (b.corrected x)‖ ≤ ‖b.target x‖ := by
    rw [← map_sub, b.base_error]
    exact b.range_le _
  rw [norm_sub_rev] at h
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (b.base_le _) h)

/-- Control the lifted residual without a bound on the norm of the back map. -/
theorem residual (hC : 0 ≤ C) (x : E) :
    ‖b.target (b.corrected x)‖ ≤ (2 + C) * ‖b.target x‖ := by
  have h : ‖b.base (x - b.corrected x)‖ ≤ ‖b.target x‖ := by
    rw [b.base_error]
    exact b.range_le _
  have hd : ‖b.base (x - b.corrected x) - b.target (x - b.corrected x)‖ ≤
      C * ‖b.target x‖ := by
    rw [b.split]
    exact (b.weight_le _).trans ((b.core_le _).trans (mul_le_mul_of_nonneg_left h hC))
  have hu := norm_le_norm_add_norm_sub (b.base (x - b.corrected x))
    (b.target (x - b.corrected x))
  have hv := norm_le_norm_add_norm_sub (b.target x) (b.target (b.corrected x))
  rw [← map_sub] at hv
  linarith only [h, hd, hu, hv]

end Box

/-- A bounded sequence through norm-convergent localized lifts has a strongly
convergent subsequence. The right-hand sides need have no limit. -/
theorem compact_image_subseq {T : ℕ → F →L[ℝ] E} {A : F →L[ℝ] E}
    (hT : Tendsto T atTop (𝓝 A)) (hA : IsCompactOperator A)
    (y : ℕ → F) (hy : ∀ n, ‖y n‖ ≤ C) :
    ∃ z : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => T (φ n) (y (φ n))) atTop (𝓝 z) := by
  obtain ⟨K, hK, hsub⟩ := hA.image_closedBall_subset_compact C
  have hmem : ∀ n, A (y n) ∈ K := fun n =>
    hsub ⟨y n, by simpa [Metric.mem_closedBall] using hy n, rfl⟩
  obtain ⟨z, _, φ, hφ, hz⟩ := hK.tendsto_subseq hmem
  have he : Tendsto (fun n => T n (y n) - A (y n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => ‖T n - A‖ * C) atTop (𝓝 0) by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hT).mul_const C)
      (fun n => norm_nonneg _) (fun n => ?_)
    exact ((T n - A).le_opNorm (y n)).trans
      (mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _))
  refine ⟨z, φ, hφ, ?_⟩
  simpa [Function.comp_def] using (he.comp hφ.tendsto_atTop).add hz

/-- Passing to the ordinary kernel needs only strong convergence on each
fixed input. Neither the original vectors nor their norms need converge. -/
theorem ordinary_kernel {b : ℕ → Box E F C} {G : E →L[ℝ] F} (hC : 0 ≤ C)
    (hG : ∀ v, Tendsto (fun n => (b n).target v) atTop (𝓝 (G v)))
    {x : ℕ → E} (hone : ∀ n, ‖(b n).base (x n)‖ = 1)
    (hzero : Tendsto (fun n => ‖(b n).target (x n)‖) atTop (𝓝 0))
    {z : E} (hz : Tendsto (fun n => (b n).corrected (x n)) atTop (𝓝 z)) :
    1 ≤ ‖z‖ ∧ G z = 0 := by
  constructor
  · have h : 1 ≤ ‖z‖ + 0 := by
      apply ge_of_tendsto (hz.norm.add hzero)
      filter_upwards with n
      simpa only [hone n] using (b n).survives (x n)
    simpa using h
  · have hl := (hzero.const_mul (2 + C)).add (tendsto_iff_norm_sub_tendsto_zero.mp hz)
    have hle : ‖G z‖ ≤ (2 + C) * 0 + 0 := by
      apply le_of_tendsto_of_tendsto (hG z).norm hl
      filter_upwards with n
      refine (norm_le_norm_add_norm_sub ((b n).target ((b n).corrected (x n))) ((b n).target z)).trans
        (add_le_add ((b n).residual hC (x n)) ?_)
      rw [← map_sub]
      exact (b n).target_le _
    simpa using hle

/-- A collapsing relative quotient produces a true nonzero opposite mode.
The compact map acts into E itself, so this excludes a threshold resonance
without applying an unbounded infinite-volume inverse to arbitrary data. -/
theorem mode_of_collapse {b : ℕ → Box E F C} {G : E →L[ℝ] F} {A : F →L[ℝ] E}
    (hC : 0 ≤ C) (hA : IsCompactOperator A)
    (ht : Tendsto (fun n => (b n).lift) atTop (𝓝 A))
    (hg : ∀ v, Tendsto (fun n => (b n).target v) atTop (𝓝 (G v)))
    {x : ℕ → E} (hone : ∀ n, ‖(b n).base (x n)‖ = 1)
    (hzero : Tendsto (fun n => ‖(b n).target (x n)‖) atTop (𝓝 0)) :
    ∃ z : E, 1 ≤ ‖z‖ ∧ G z = 0 := by
  let y := fun n => (b n).core ((b n).base (x n))
  have hy : ∀ n, ‖y n‖ ≤ C := fun n => by
    simpa only [y, hone n, mul_one] using (b n).core_le ((b n).base (x n))
  obtain ⟨z, φ, hφ, hz⟩ := compact_image_subseq ht hA y hy
  exact ⟨z, ordinary_kernel (b := b ∘ φ) (x := x ∘ φ) hC
    (fun v => (hg v).comp hφ.tendsto_atTop) (fun n => hone (φ n))
    (hzero.comp hφ.tendsto_atTop) hz⟩

/-- The index is the side of the box. The predicate may include all allowed
depths and all stationary histories on each side, with no preferred limit. -/
def ClusterControl (allowed : ℕ → Box E F C → Prop) : Prop :=
  ∀ (side : ℕ → ℕ) (b : ℕ → Box E F C), (∀ k, k ≤ side k) →
    (∀ k, allowed (side k) (b k)) →
    ∃ (φ : ℕ → ℕ) (A : F →L[ℝ] E) (G : E →L[ℝ] F), StrictMono φ ∧
      IsCompactOperator A ∧ Tendsto (fun n => (b (φ n)).lift) atTop (𝓝 A) ∧
      (∀ v, Tendsto (fun n => (b (φ n)).target v) atTop (𝓝 (G v))) ∧
      Function.Injective G

/-- Uniformity in every allowed box on every sufficiently large side.
Only the reference norm is set to one. -/
theorem normalized_floor {allowed : ℕ → Box E F C → Prop}
    (hC : 0 ≤ C) (hc : ClusterControl allowed) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ b, allowed n b →
      ∀ x, ‖b.base x‖ = 1 → δ ≤ ‖b.target x‖ := by
  by_contra! h
  have bad : ∀ k : ℕ, ∃ n ≥ k, ∃ b, allowed n b ∧
      ∃ x, ‖b.base x‖ = 1 ∧ ‖b.target x‖ < 1 / ((k : ℝ) + 1) :=
    fun k => h _ (by positivity) k
  choose side hs b hb x hx he using bad
  have hzero : Tendsto (fun k => ‖(b k).target (x k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun k => (he k).le)
  obtain ⟨φ, A, G, hφ, hA, ht, hg, hinj⟩ := hc side b hs hb
  obtain ⟨z, hz, hker⟩ := mode_of_collapse (b := b ∘ φ) (x := x ∘ φ)
    hC hA ht hg (fun n => hx (φ n)) (hzero.comp hφ.tendsto_atTop)
  have heq : z = 0 := hinj (hker.trans (map_zero G).symm)
  rw [heq, norm_zero] at hz
  exact (not_le_of_gt zero_lt_one) hz

/-- Relative Gram inequality with a common positive constant. -/
theorem relative_floor {allowed : ℕ → Box E F C → Prop}
    (hC : 0 ≤ C) (hc : ClusterControl allowed) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ b, allowed n b →
      ∀ x, γ * ‖b.base x‖ ^ 2 ≤ ‖b.target x‖ ^ 2 := by
  obtain ⟨δ, hδ, N, hf⟩ := normalized_floor hC hc
  refine ⟨δ ^ 2, by positivity, N, ?_⟩
  intro n hn b hb x
  rcases (norm_nonneg (b.base x)).eq_or_lt with h | h
  · rw [← h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  have hu : ‖b.base (‖b.base x‖⁻¹ • x)‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le),
      inv_mul_cancel₀ h.ne']
  have hl := hf n hn b hb _ hu
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le),
    ← div_eq_inv_mul, le_div_iff₀ h] at hl
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hl 2

end XuGap.Sprint29

#print axioms XuGap.Sprint29.Box.base_error
#print axioms XuGap.Sprint29.Box.survives
#print axioms XuGap.Sprint29.Box.residual
#print axioms XuGap.Sprint29.compact_image_subseq
#print axioms XuGap.Sprint29.ordinary_kernel
#print axioms XuGap.Sprint29.mode_of_collapse
#print axioms XuGap.Sprint29.normalized_floor
#print axioms XuGap.Sprint29.relative_floor
