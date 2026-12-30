import XuGap.RealCutoff

/-!
# The fifth-power lift for components of the continuum multiplet

The input upper bound at small energy can have any positive endpoint.
The original polynomial bound fills in the interval up to one and
controls arbitrarily high energies.
-/

noncomputable section

open Filter Topology

namespace XuGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
  (A : PointForm S.resolution.pieces)

def originOp (e : ℝ) := physicalPoint A e 0

theorem origin_growth {e₀ C : ℝ} (he : 0 < e₀)
    (h : ∀ e, 0 < e → e ≤ e₀ → ‖originOp A e‖ ≤ C * e^5) :
    ∃ B n, FieldGrowth (originOp A) 5 B n := by
  let B := max (fieldConstant A) (max C (fieldConstant A * 2^(fieldDegree A) / e₀^5))
  have hB := le_max_left (fieldConstant A) (max C (fieldConstant A * 2^(fieldDegree A) / e₀^5))
  have hc := fieldConstant_nonneg A
  refine ⟨B,fieldDegree A,by norm_num,hc.trans hB,?_,?_⟩
  · intro e h0 h1
    rw [show (5:ℝ) = ((5 : ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rcases le_total e e₀ with h' | h'
    · exact (h e h0 h').trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    have hk : fieldConstant A * 2^(fieldDegree A) / e₀^5 ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (physicalPoint_bound A h0.le 0).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+e ≤ 2) _) hc).trans
        (((div_le_iff₀ (by positivity : 0 < e₀^5)).mp hk).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h' _) (hc.trans hB))))
  · intro e h1
    have h0 := zero_le_one.trans h1
    exact (physicalPoint_bound A h0 0).trans
      (mul_le_mul_of_nonneg_right hB (by positivity))

variable {κ : Type*} [Fintype κ] [Nonempty κ]

end XuGap
