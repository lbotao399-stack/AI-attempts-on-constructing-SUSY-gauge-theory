import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Original narrow complex trial strip. The dimension loss
is paid in the same normalization, with no global-volume
factor and without a new Gaussian fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked

theorem actualCanonicalR0NarrowTrialJan02
    (β:ℂ)(y s:ℝ)(hs:0<s)(hb:0<β.re)(hScale:y≤2*β.re)
    (hStrip:|β.im|≤3*y/s^30):
    ‖β‖/β.re≤Real.exp (18/s^60):=by
  have hs30:0<s^30:=pow_pos hs _
  have hi:|β.im|/β.re≤6/s^30:=by
    apply (div_le_iff₀ hb).mpr
    calc
      _≤3*y/s^30:=hStrip
      _≤6*β.re/s^30:=div_le_div_of_nonneg_right (by linarith) hs30.le
      _=_:=by ring
  have h2:0≤|β.im|/β.re:=div_nonneg (abs_nonneg _) hb.le
  have h6:0≤6/s^30:=div_nonneg (by norm_num) hs30.le
  have hsq:‖β‖^2=β.re^2+β.im^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hnorm:(‖β‖/β.re)^2=1+(|β.im|/β.re)^2:=by
    rw [div_pow,hsq,div_pow,sq_abs]
    field_simp
    ring
  have him:(|β.im|/β.re)^2≤36/s^60:=by
    calc
      _≤(6/s^30)^2:=by nlinarith [mul_le_mul hi hi h2 h6]
      _=_:=by rw [div_pow,←pow_mul]; norm_num
  have hE:(Real.exp (18/s^60))^2=Real.exp (36/s^60):=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have hfinal:(‖β‖/β.re)^2≤(Real.exp (18/s^60))^2:=by
    rw [hnorm,hE]
    exact (by linarith : 1+(|β.im|/β.re)^2≤36/s^60+1).trans
      (Real.add_one_le_exp _)
  nlinarith [div_nonneg (norm_nonneg β) hb.le,Real.exp_pos (18/s^60)]

end Step17Source.Occupied.Marked
