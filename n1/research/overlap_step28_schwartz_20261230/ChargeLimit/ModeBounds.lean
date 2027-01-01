import ChargeLimit.ModePhase

/-! Uniform long-wave bounds and a two-sided principal-zone comparison. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def lengthSq (p : Momentum) := ∑ i, p i ^ 2

theorem quadratic (p : Momentum) : defect (phase p) ≤ lengthSq p / 2 := by
  rw [defect,lengthSq,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_phase]
  linarith [Real.one_sub_sq_div_two_le_cos (x:=p i)]

lemma at_most_eight (p : Momentum) : defect (phase p) ≤ 8 := by
  have he : ∑ i : Fin 4, (2:ℝ) = 8 := by norm_num
  rw [← he,defect]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_phase]
  linarith [Real.neg_one_le_cos (p i)]

theorem even_bound (p : Momentum) :
    0 ≤ scalar (phase p) ∧ scalar (phase p) ≤ lengthSq p := by
  have h := phase_unitary p
  have hn := h.nonneg
  exact ⟨(div_nonneg hn (by positivity)).trans h.scalar_bound.1,
    by linarith [h.scalar_bound.2,quadratic p]⟩

theorem principal {p : Momentum} (hp : ∀ i, |p i| ≤ Real.pi) :
    2 / (9 * Real.pi ^ 2) * lengthSq p ≤ scalar (phase p) := by
  have hd : 2 / Real.pi ^ 2 * lengthSq p ≤ defect (phase p) := by
    rw [lengthSq,Finset.mul_sum,defect]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_phase]
    linarith [Real.cos_le_one_sub_mul_cos_sq (hp i)]
  have h := phase_unitary p
  have hn := h.nonneg
  apply le_trans _ h.scalar_bound.1
  calc
    _ = (2 / Real.pi ^ 2 * lengthSq p) / 9 := by ring
    _ ≤ defect (phase p) / 9 := by linarith
    _ ≤ _ := div_le_div_of_nonneg_left hn (by positivity) (by linarith [at_most_eight p])

theorem odd_centered (p : Momentum) (i : Fin 4) :
    |vector (phase p) i - Real.sin (p i)| ≤ |p i| * (lengthSq p ^ 2 / 8) := by
  have h := phase_unitary p
  rw [← sine_phase]
  refine (h.vector_bound i).trans (mul_le_mul ?_ ?_ (by positivity) (abs_nonneg _))
  · rw [sine_phase]
    exact Real.abs_sin_le_abs
  nlinarith [sq_le_sq₀ h.nonneg (h.nonneg.trans (quadratic p)) |>.mpr (quadratic p)]

theorem odd_bound (p : Momentum) (i : Fin 4) :
    |vector (phase p) i - p i| ≤ |p i| * (lengthSq p ^ 2 / 8) + |p i| ^ 3 / 6 := by
  refine (abs_sub_le _ (Real.sin (p i)) _).trans (add_le_add (odd_centered p i) ?_)
  rw [abs_sub_comm]
  exact Real.abs_sub_sin_le _

end ChargeLimit.Dispersion
