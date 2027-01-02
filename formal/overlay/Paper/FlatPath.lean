import Paper.Holonomy

/-! # The seam determinant on the one-parameter subgroup -/

namespace Paper.FlatMode
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

set_option maxHeartbeats 900000 in
lemma axis (t : ℝ) :
    let c : ℂ := Real.cos t
    let s : ℂ := Real.sin t
    adjoint (arc 2 t) = !![c^2-s^2,2*c*s,0; -2*c*s,c^2-s^2,0; 0,0,c^2+s^2] := by
  intro c s
  have q : (arc 2 t).val = !![c+Complex.I*s,0;0,c-Complex.I*s] := by
    rw [arc]
    change c • 1 + (Complex.I*s) • pauli 2 = _
    rw [show pauli 2=!![(1:ℂ),0;0,-1] by rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]
  have hc : star c=c := by simp only [c,Complex.star_def,Complex.conj_ofReal]
  have hs : star s=s := by simp only [s,Complex.star_def,Complex.conj_ofReal]
  ext i j
  simp only [adjoint,of_apply,q,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pauli,hc,hs] <;> ring_nf <;> simp [c,s]
  ring

theorem seam_det (t : ℝ) :
    (1+adjoint (arc 2 t)).det = 8*(Real.cos t:ℂ)^2 := by
  have unit : (Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2=1 := by exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [axis,det_fin_three]
  simp only [Matrix.add_apply,Matrix.one_apply,unit]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]
  linear_combination (2*((Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2-1)) * unit

variable {N : ℕ+} (cut : Lattice N)

/-- Move along flat fields with no zero modes right up to the singular field. -/
theorem approach {t : ℝ} (a : 0<t) (b : t<Real.pi) :
    berezinOn (gaussianOn (onSpin chargeConj *
      overlap cut (torus cut (arc 2 (Real.pi/2-t))))) ≠ 0 := by
  have h := nonsingular cut (arc 2 (Real.pi/2-t)) (by
    rw [seam_det,Real.cos_pi_div_two_sub]
    have s := Real.sin_pos_of_pos_of_lt_pi a b
    positivity)
  let U := torus cut (arc 2 (Real.pi/2-t))
  have r : Regular U := by intro x i j _; simp [U,torus_flat,adjoint_one]
  have d : (onSpin chargeConj * overlap cut U).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero field_unit.ne_zero h
  have e := Berezin.square_norm _ (charge_overlap cut U r)
  intro z
  rw [z] at e
  exact d (by simpa using e.symm)

end
end Paper.FlatMode
