import TargetReconstruction.Rotation.Nodes

/-! # Two elementary circles in SU(2) and their Euler decomposition -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

private lemma circle (t : ℝ) :
    (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq t

def z (t : ℝ) : SL2 :=
  ⟨!![(Real.cos t : ℂ) + Real.sin t * I, 0;
      0, (Real.cos t : ℂ) - Real.sin t * I], by
    rw [Matrix.det_fin_two_of]
    linear_combination circle t - (Real.sin t : ℂ)^2 * I_sq⟩

def y (t : ℝ) : SL2 :=
  ⟨!![(Real.cos t : ℂ), Real.sin t; -(Real.sin t : ℂ), Real.cos t], by
    rw [Matrix.det_fin_two_of]
    linear_combination circle t⟩

structure Circle (a : ℝ → SL2) : Prop where
  zero : a 0 = 1
  add : ∀ s t, a (s + t) = a s * a t
  unitary : ∀ t, (a t).val ∈ unitaryGroup (Fin 2) ℂ
  diff : ∀ i j, DifferentiableAt ℝ (fun t => (a t).val i j) 0

set_option maxHeartbeats 800000 in
lemma zCircle : Circle z where
  zero := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [z]
  add s t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add, Real.cos_add, -ofReal_sin, -ofReal_cos] <;>
      linear_combination -(Real.sin s : ℂ) * (Real.sin t : ℂ) * I_sq
  unitary t := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -ofReal_sin, -ofReal_cos] <;>
      linear_combination circle t - (Real.sin t : ℂ)^2 * I_sq
  diff i j := by
    fin_cases i <;> fin_cases j <;> simp [z] <;> fun_prop

lemma yCircle : Circle y where
  zero := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [y]
  add s t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [y, Matrix.mul_apply, Fin.sum_univ_two, Real.sin_add, Real.cos_add, -ofReal_sin, -ofReal_cos] <;> ring
  unitary t := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -ofReal_sin, -ofReal_cos] <;>
      first | ring1 | linear_combination circle t
  diff i j := by
    fin_cases i <;> fin_cases j <;> simp [y] <;> fun_prop

lemma Circle.neg {a : ℝ → SL2} (h : Circle a) : Circle (fun t => a (-t)) where
  zero := by simpa using h.zero
  add s t := by simp only [neg_add, h.add]
  unitary t := h.unitary _
  diff i j := by
    exact (show DifferentiableAt ℝ (fun t => (a t).val i j) (-(0:ℝ)) by simpa using h.diff i j).comp 0
      (show DifferentiableAt ℝ (fun t : ℝ => -t) 0 by fun_prop)

lemma Circle.half {a : ℝ → SL2} (h : Circle a) : Circle (fun t => a (t / 2)) where
  zero := by simpa using h.zero
  add s t := by simp only [add_div, h.add]
  unitary t := h.unitary _
  diff i j := by
    have d : DifferentiableAt ℝ (fun t : ℝ => t / 2) 0 := by fun_prop
    exact (show DifferentiableAt ℝ (fun t => (a t).val i j) ((0:ℝ)/2) by
      simpa using h.diff i j).comp 0 d

end
end TargetReconstruction.Rotation.Integration

