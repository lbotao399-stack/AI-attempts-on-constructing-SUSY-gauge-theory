import BilinearMass

/-! # Exact one-point formula with the original subtraction and fixed gauge law -/
namespace Paper.Occupied
open Matrix Polynomial MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

private theorem affine_gaussian {n : Type*} [Fintype n] [DecidableEq n]
    (M A : Matrix n n ℂ) :
    HasDerivAt (fun t : ℝ => berezinOn (gaussianOn (M + (t:ℂ) • A)))
      (berezinOn (gaussianOn M * form A)) 0 := by
  have hh : Slope (fun t : ℝ => gaussianOn (M + (t:ℂ) • A))
      (gaussianOn (M + ((0:ℝ):ℂ) • A) * form A) := by
    apply slope_gaussian
    intro i j
    simpa [Matrix.smul_apply] using
      (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (A i j)).const_add (M i j))
  simpa only [Complex.ofReal_zero,zero_smul,add_zero] using hh berezinOn

private theorem mass_tangent (U : GaugeField N) (m t : ℝ) :
    onSpin chargeConj * massive cut U (m + (1-m)*t) =
      onSpin chargeConj * massive cut U m +
      (t:ℂ) • (onSpin chargeConj - onSpin chargeConj * massive cut U m) := by
  rw [Complex.coe_smul]
  simp only [massive, mul_add,mul_smul_comm,mul_one]
  module

theorem massPoly_tangent (U : GaugeField N) (hu : Regular U) (m : ℝ) :
    let M := onSpin chargeConj * massive cut U m
    berezinOn (gaussianOn M * form (onSpin chargeConj - M)) =
      (((1-m) * (massPoly cut U).derivative.eval m : ℝ):ℂ) * massIntegral N := by
  intro M
  let x := fun t : ℝ => m + (1-m)*t
  have hx : HasDerivAt x (1-m) 0 := by
    simpa [x] using (((hasDerivAt_id' (0:ℝ)).const_mul (1-m)).const_add m)
  have hd := ((((massPoly cut U).hasDerivAt (x 0)).comp 0 hx).ofReal_comp.mul_const
    (massIntegral N))
  have he : (fun t : ℝ => berezinOn (gaussianOn (M + (t:ℂ) • (onSpin chargeConj - M)))) =
      (fun t : ℝ => (((massPoly cut U).eval (x t):ℝ):ℂ) * massIntegral N) := by
    funext t
    rw [massPoly_eval,Complex.conj_eq_iff_re.mp (gluino_real cut U hu (x t)),
      ← gluino_berezin cut U hu (x t)]
    unfold x M
    rw [mass_tangent]
    rfl
  have hg := affine_gaussian M (onSpin chargeConj - M)
  rw [he] at hg
  simpa only [Function.comp_apply,Function.comp_def,x,mul_zero,zero_mul,add_zero,mul_comm] using hg.unique hd

theorem massPoly_chiral (U : GaugeField N) (hu : Regular U)
    (V : GaugeField (N*2)) (m : ℝ) :
    let M := onSpin chargeConj * massive cut U m
    berezin (gaussian M * ((1/2:ℂ) • ∑ x : Lattice N,
      (latticeField x V (.bilinear true) + latticeField x V (.bilinear false)))) /
        massIntegral N = (((1-m) * (massPoly cut U).derivative.eval m : ℝ):ℂ) := by
  intro M
  have hf : form (onSpin chargeConj - M) = form (onSpin chargeConj) - form M := by
    rw [eq_sub_iff_add_eq,← form_add,sub_add_cancel]
  have h := massPoly_tangent cut U hu m
  dsimp only at h
  rw [div_eq_iff (mass_ne (N:=N))]
  rw [bilinear_charge_sum]
  change berezinOn (gaussianOn M * _) = _
  rw [← h,hf,mul_sub,mul_sub,map_sub,map_sub,mul_smul_comm,mul_one,map_smul,
    smul_eq_mul,gaussian_degree]

end
end Paper.Occupied
