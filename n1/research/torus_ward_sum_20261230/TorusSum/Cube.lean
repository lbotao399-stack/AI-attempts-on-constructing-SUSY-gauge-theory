import SchwartzKernel.Compact
import SchwartzKernel.Translate

/-! # The cube of two periods, and a partition of unity on the torus -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open Filter Metric

namespace TorusSum

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- `|x_μ| < d`: two periods in each direction. -/
def cube (d : ℝ) : Set E := {x | ∀ μ, |x μ| < d}

/-- The period with integers `k`. -/
def per (d : ℝ) (k : Fin 4 → ℤ) : E := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => d * k μ

@[simp] theorem per_apply (d : ℝ) (k : Fin 4 → ℤ) (μ : Fin 4) : per d k μ = d * k μ := rfl

/-- The periods that join two points of the cube. -/
def box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => {-1, 0, 1}

theorem isOpen_cube (d : ℝ) : IsOpen (cube d) := by
  have : cube d = ⋂ μ : Fin 4, {x : E | |x μ| < d} := by ext x; simp [cube]
  rw [this]
  exact isOpen_iInter_of_finite fun μ => isOpen_lt (by fun_prop) continuous_const

theorem mem_box {d : ℝ} (hd : 0 < d) {x : E} {k : Fin 4 → ℤ} (hx : x ∈ cube d) (hk : x + per d k ∈ cube d) : k ∈ box := by
  refine Fintype.mem_piFinset.2 fun μ => ?_
  have h1 := abs_lt.1 (hx μ)
  have h2 := abs_lt.1 (hk μ)
  rw [PiLp.add_apply, per_apply] at h2
  have a : (k μ : ℝ) < 2 := by by_contra h; push_neg at h; nlinarith
  have b : (-2 : ℝ) < k μ := by by_contra h; push_neg at h; nlinarith
  have a' : k μ < 2 := by exact_mod_cast a
  have b' : -2 < k μ := by exact_mod_cast b
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ## One direction -/

def step (d t : ℝ) : ℝ := Real.smoothTransition ((t + 3 * d / 4) / (d / 2))

theorem step_zero {d t : ℝ} (hd : 0 < d) (h : t ≤ -(3 * d / 4)) : step d t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem step_one {d t : ℝ} (hd : 0 < d) (h : -(d / 4) ≤ t) : step d t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

def hat (d t : ℝ) : ℝ := step d t - step d (t - d)

theorem hat_zero {d t : ℝ} (hd : 0 < d) (h : 3 * d / 4 ≤ |t|) : hat d t = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [hat, step_zero hd h, step_zero hd (by linarith), sub_zero]
  · rw [hat, step_one hd (by linarith), step_one hd (by linarith), sub_self]

theorem hat_sum {d t : ℝ} (hd : 0 < d) (h : |t| < d) : ∑ j ∈ ({-1, 0, 1} : Finset ℤ), hat d (t + d * j) = 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have a : step d (t + d * ((-1 : ℤ) : ℝ) - d) = 0 := step_zero hd (by push_cast; linarith)
  have b : step d (t + d * ((1 : ℤ) : ℝ)) = 1 := step_one hd (by push_cast; linarith)
  have e : t + d * ((0 : ℤ) : ℝ) - d = t + d * ((-1 : ℤ) : ℝ) := by push_cast; ring
  have e' : t + d * ((1 : ℤ) : ℝ) - d = t + d * ((0 : ℤ) : ℝ) := by push_cast; ring
  rw [hat, hat, hat, a, b, e, e']; ring

theorem contDiff_hat (d : ℝ) : ContDiff ℝ ∞ (hat d) := by
  have s : ContDiff ℝ ∞ (step d) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  exact s.sub (s.comp (contDiff_id.sub contDiff_const))

/-! ## Four directions -/

theorem exists_partition {d : ℝ} (hd : 0 < d) : ∃ χ : 𝓢(E, ℂ), HasCompactSupport χ ∧ tsupport χ ⊆ cube d ∧
    ∀ x ∈ cube d, ∑ k ∈ box, χ (x + per d k) = 1 := by
  let u : E → ℝ := fun x => ∏ μ, hat d (x μ)
  let K : Set E := {x | ∀ μ, |x μ| ≤ 3 * d / 4}
  have cK : IsClosed K := by
    have : K = ⋂ μ : Fin 4, {x : E | |x μ| ≤ 3 * d / 4} := by ext x; simp [K]
    rw [this]
    exact isClosed_iInter fun μ => isClosed_le (by fun_prop) continuous_const
  have sK : K ⊆ closedBall 0 (4 * d) := by
    intro x hx
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    calc ∑ μ, ‖x μ‖ ^ 2 ≤ ∑ _μ : Fin 4, d ^ 2 :=
          Finset.sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) ((hx μ).trans (by linarith)) 2
      _ = 4 * d ^ 2 := by simp
      _ ≤ (4 * d) ^ 2 := by nlinarith [sq_nonneg d]
  have hK : IsCompact K := (isCompact_closedBall 0 (4 * d)).of_isClosed_subset cK sK
  have su : Function.support u ⊆ K := by
    intro x hx μ
    by_contra h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ μ) (hat_zero hd (not_le.1 h).le))
  have h1 : ContDiff ℝ ∞ u := contDiff_prod fun μ _ => (contDiff_hat d).comp (contDiff_euclidean.1 contDiff_id μ)
  have h2 : ContDiff ℝ ∞ fun x => (u x : ℂ) := Complex.ofRealCLM.contDiff.comp h1
  have su' : Function.support (fun x => (u x : ℂ)) ⊆ K := fun x hx => su fun h => hx (by simp [h])
  have ts : tsupport (fun x => (u x : ℂ)) ⊆ K := closure_minimal su' cK
  have hc : HasCompactSupport fun x => (u x : ℂ) := hK.of_isClosed_subset (isClosed_tsupport _) ts
  refine ⟨SchwartzKernel.ofCompact _ h2 hc, hc, ts.trans fun x hx μ => (hx μ).trans_lt (by linarith), fun x hx => ?_⟩
  change ∑ k ∈ box, ((∏ μ, hat d (x μ + d * k μ) : ℝ) : ℂ) = 1
  rw [← Complex.ofReal_sum, box, ← Finset.prod_univ_sum (fun _ => ({-1, 0, 1} : Finset ℤ)) fun μ j => hat d (x μ + d * j)]
  rw [Finset.prod_congr rfl fun μ _ => hat_sum hd (hx μ), Finset.prod_const_one, Complex.ofReal_one]

end TorusSum
