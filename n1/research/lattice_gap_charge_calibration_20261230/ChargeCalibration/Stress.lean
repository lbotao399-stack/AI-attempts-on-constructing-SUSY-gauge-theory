import ChargeCalibration.Contact

namespace ChargeCalibration
open GoT XuGap.NativeSchwartz

/-- Taking the real parts of the spin coordinates is not entrywise real
part of the matrix. Some frame matrices are imaginary. -/
noncomputable def realFrame (X : M2) : M2 :=
  ∑ ν, (component ν X).re • tm ν

theorem realFrame_sum (a : ℝ) (v : Fin 4 → ℂ) :
    realFrame (∑ ν, ((a : ℂ) * v ν) • tm ν) = ∑ ν, (a * (v ν).re) • tm ν := by
  unfold realFrame
  apply Finset.sum_congr rfl
  intro μ _
  rw [spin_sum μ (fun ν => (a : ℂ) * v ν)]
  simp [Complex.mul_re]

theorem realFrame_axis (x : ℝ) (μ : Fin 4) :
    realFrame (x • tm μ) = x • tm μ := by
  unfold realFrame
  rw [Finset.sum_eq_single μ]
  · simp [LinearMap.map_smul_of_tower, spin_table, Complex.real_smul]
  · intro ν _ hν
    simp [LinearMap.map_smul_of_tower, spin_table, hν]
  · simp

variable {a m r V : ℝ} {Θ : Stress}

theorem stress_real (h : ContactLimit a m r V Θ) (ha : 0 < a) (μ ν : Fin 4) :
    (Θ μ ν).im = 0 := by
  have he := congrArg (component ν) (contact_identity h μ)
  rw [spin_sum ν (fun i => (a : ℂ) * Θ μ i), LinearMap.map_smul_of_tower, spin_table] at he
  have hi := congrArg Complex.im he
  have hz : a * (Θ μ ν).im = 0 := by
    split_ifs at hi <;> simpa [Complex.real_smul, Complex.mul_im] using hi
  exact (mul_eq_zero.mp hz).resolve_left ha.ne'

theorem stress_values (h : ContactLimit a m r V Θ) (ha : 0 < a) :
    (∀ μ ν, (Θ μ ν).re = if μ = ν then r * (-m/a) * V else 0) ∧
      stressTrace Θ = 4 * r * (-m/a) * V := by
  refine originalU05CurrentFluxTrace851 tm real_independent a m r V ha.ne'
    (fun μ ν => (Θ μ ν).re) ?_
  intro μ
  rw [← realFrame_sum a (Θ μ), contact_identity h μ, realFrame_axis]

end ChargeCalibration

#print axioms ChargeCalibration.realFrame_sum
#print axioms ChargeCalibration.realFrame_axis
#print axioms ChargeCalibration.stress_real
#print axioms ChargeCalibration.stress_values
