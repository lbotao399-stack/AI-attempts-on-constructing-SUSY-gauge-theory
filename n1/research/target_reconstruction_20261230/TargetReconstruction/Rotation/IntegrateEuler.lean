import TargetReconstruction.Rotation.IntegrateAxes

/-! # Euler angles of a unitary special linear matrix -/

namespace TargetReconstruction.Rotation.Integration
open Matrix Paper Complex
open scoped ComplexConjugate ContDiff Topology
noncomputable section

private lemma entries (A : SL2) (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    A.val 1 1 = conj (A.val 0 0) ∧ A.val 1 0 = -conj (A.val 0 1) := by
  have e : (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = star A.val := by
    calc
      _ = (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (A.val * star A.val) := by rw [mem_unitaryGroup_iff.mp h, mul_one]
      _ = _ := by
        rw [← mul_assoc]
        change (↑(A⁻¹ * A) : Matrix (Fin 2) (Fin 2) ℂ) * star A.val = _
        rw [inv_mul_cancel]
        exact one_mul _
  have e : A.val.adjugate = star A.val := (Matrix.SpecialLinearGroup.coe_inv A).symm.trans e
  rw [adjugate_fin_two] at e
  have d := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) e
  have f := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) e
  simp [Matrix.star_apply] at d f
  exact ⟨d, by rw [← f, neg_neg]⟩

private lemma polar (u : ℂ) :
    (‖u‖ : ℂ) * ((Real.cos u.arg : ℂ) + Real.sin u.arg * I) = u := by
  simp [← Complex.exp_mul_I]

lemma euler (A : SL2) (h : A.val ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ r s t, A = z r * y s * z t := by
  let u := A.val 0 0
  let v := A.val 0 1
  have n : ‖u‖^2 + ‖v‖^2 = 1 := by
    have h0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0)
      (mem_unitaryGroup_iff.mp h)
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_conj] at h0
    simpa [u,v,Complex.sq_norm] using congrArg Complex.re h0
  let s := Real.arccos ‖u‖
  have c : Real.cos s = ‖u‖ :=
    Real.cos_arccos (by linarith [norm_nonneg u]) (by nlinarith [sq_nonneg ‖v‖])
  have d : Real.sin s = ‖v‖ := by
    rw [Real.sin_arccos, show 1 - ‖u‖^2 = ‖v‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  let r := (u.arg + v.arg) / 2
  let t := (u.arg - v.arg) / 2
  let B := z r * y s * z t
  have hb : B.val ∈ unitaryGroup (Fin 2) ℂ :=
    (unitaryGroup _ ℂ).mul_mem ((unitaryGroup _ ℂ).mul_mem
      (zCircle.unitary r) (yCircle.unitary s)) (zCircle.unitary t)
  have e : B.val 0 0 = u := by
    have p := polar u
    rw [show u.arg = r + t by unfold r t; ring] at p
    simp [B,z,y,Matrix.mul_apply, Fin.sum_univ_two, c,
      Real.cos_add, Real.sin_add, -ofReal_sin, -ofReal_cos] at p ⊢
    linear_combination p + (‖u‖ : ℂ) * (Real.sin r : ℂ) * (Real.sin t : ℂ) * I_sq
  have f : B.val 0 1 = v := by
    have p := polar v
    rw [show v.arg = r - t by unfold r t; ring] at p
    simp [B,z,y,Matrix.mul_apply, Fin.sum_univ_two, d,
      Real.cos_sub, Real.sin_sub, -ofReal_sin, -ofReal_cos] at p ⊢
    linear_combination p - (‖v‖ : ℂ) * (Real.sin r : ℂ) * (Real.sin t : ℂ) * I_sq
  refine ⟨r,s,t,Subtype.ext ?_⟩
  change A.val = B.val
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact e.symm
  · exact f.symm
  · exact (entries A h).2.trans ((entries B hb).2.trans (congrArg (fun w : ℂ => -conj w) f)).symm
  · exact (entries A h).1.trans ((entries B hb).1.trans (congrArg conj e)).symm

end
end TargetReconstruction.Rotation.Integration

