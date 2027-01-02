import Paper.GluinoGap
import Paper.Positivity

/-! # The positive mass interval

The reference mass fixes the orientation once. No restriction m ≤ 1
is needed for the sign at a fixed regular gauge field. -/

namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

theorem mass_bounds (h : Regular U) (m : ℝ) (v : Component N → ℂ) :
    sq (massive cut U m *ᵥ v)=m^2*sq v+(1-m^2)*sq (overlap cut U *ᵥ v) ∧
    min (m^2) 1*sq v ≤ sq (massive cut U m *ᵥ v) ∧
    sq (massive cut U m *ᵥ v) ≤ max (m^2) 1*sq v := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
  have t := overlap_real (YM.CF.Lat.frame adjointHom U cut) s
  rw [overlap_is cut U h] at t
  have r := congrArg (fun A => form' A v) t
  simp only [form'_add,form_star,form_smul,form_square] at r
  have p := sq_nonneg' ((1-overlap cut U) *ᵥ v)
  rw [← form_square,star_sub,star_one,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,form_sub,form_sub,form_sub,form_one,form_star,form_square] at p
  have g : sq (overlap cut U *ᵥ v) ≤ sq v := by linarith
  have e : sq (massive cut U m *ᵥ v)=m^2*sq v+(1-m^2)*sq (overlap cut U *ᵥ v) := by
    rw [← form_square,massive,star_add,star_smul,star_smul,star_trivial m,star_trivial (1-m),star_one,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
      form'_add,form_smul,form_one,form_square,form_star]
    rw [show form' (overlap cut U) v=sq (overlap cut U *ᵥ v) by linarith]
    ring
  refine ⟨e,?_⟩
  rw [e]
  have a := sq_nonneg' (overlap cut U *ᵥ v)
  rcases le_total (m^2) 1 with l|l
  · rw [min_eq_left l,max_eq_right l]
    constructor <;> nlinarith
  · rw [min_eq_right l,max_eq_left l]
    constructor <;> nlinarith

theorem gluino_positive_mass (h : Regular U) {m : ℝ} (p : 0 < m) :
    0<gluinoIntegral cut U m 0 := by
  rcases le_total m 1 with k|k
  · exact gluino_pos cut U h p k
  let f := fun t : ℝ => (gluinoIntegral cut U t 0).re
  have c : Continuous f := Complex.continuous_re.comp (gluino_continuous cut U 0)
  have im (t) := Complex.conj_eq_iff_im.mp (gluino_real cut U h t)
  refine Complex.lt_def.mpr ⟨?_,(im m).symm⟩
  change 0 < f m
  by_contra! n
  have u : 0 < f 1 := (Complex.lt_def.mp (gluino_pos cut U h zero_lt_one le_rfl)).1
  obtain ⟨t,ht,z⟩ := intermediate_value_Icc' k c.continuousOn ⟨n,u.le⟩
  have e : gluinoIntegral cut U t 0=0 := Complex.ext z (im t)
  apply massive_det cut U h (zero_lt_one.trans_le ht.1)
  rw [← gluino_sq cut U h,e]
  simp

end Paper
