import SeaRows.Tests

/-! At the reference field the interpolation has norm at most one and exactly evaluates the total variation. Away from it only the norm of the moving matrix is needed. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

def interpolate (S : Finset ℝ) (z : ℝ → ℂ) (c : ℝ) : ℂ :=
  ∑ a ∈ S, z a * ∏ b ∈ S.erase a, (((c^2 - b^2)/(a^2 - b^2) : ℝ) : ℂ)

include h in
theorem interpolated_test (z : ℝ → ℂ) : LocalTest U (interpolate (spectrumRows U) z) := by
  unfold interpolate
  exact test_sum (s:=spectrumRows U) (fun a =>
    test_mul (constant_test U (z a))
      (test_prod (s:=(spectrumRows U).erase a) (fun b => test_factor h a b)))

theorem interpolate_on (z : ℝ → ℂ) (c : ℝ) (hc : c ∈ spectrumRows U) :
    interpolate (spectrumRows U) z c = z c := by
  unfold interpolate
  rw [Finset.sum_eq_single_of_mem c hc]
  · rw [Finset.prod_eq_one,mul_one]
    intro b hb
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
    have t : c^2 ≠ b^2 := by
      intro e
      exact hne (by simpa only [Real.sqrt_sq (height_nonneg hm),
        Real.sqrt_sq (height_nonneg hc)] using congrArg Real.sqrt e.symm)
    rw [div_self (sub_ne_zero.mpr t),Complex.ofReal_one]
  · intro d _ hd
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hd,hc⟩),mul_zero]
    simp

def phases (U : Config n) (A : Op n) (f g : Row n) : ℝ → ℂ :=
  interpolate (spectrumRows U) (fun c => phase (piece U A f g c))

theorem attained {A B : Op n} {f g : Row n} (hw : Multiplier U B (phases U A f g)) :
    ‖B‖ ≤ 1 ∧ ‖line (B * A) f g‖ = variation U A f g := by
  constructor
  · apply phase_contract hw
    intro c hc
    rw [phases,interpolate_on _ _ hc,phase_norm]
  · have e : line (B * A) f g = (variation U A f g : ℂ) := by
      rw [evaluate hw,variation,Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [phases,interpolate_on _ _ hc,phase_read]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (variation_nonneg _ _ _ _)]

#print axioms XuGap.SeaRows.interpolate
#print axioms XuGap.SeaRows.interpolated_test
#print axioms XuGap.SeaRows.interpolate_on
#print axioms XuGap.SeaRows.phases
#print axioms XuGap.SeaRows.attained

end XuGap.SeaRows
