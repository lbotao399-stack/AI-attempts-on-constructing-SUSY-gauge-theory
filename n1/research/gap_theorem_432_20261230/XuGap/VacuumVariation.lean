import XuGap.BandActions
import XuGap.TimelikeOdd

/-!
# Both supercharge orders on the timelike vacuum subspace
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {E τ j s : ℝ} {P Q V L : H →L[ℂ] H} {Ω : H} {A : Momentum → H →L[ℂ] H}
  {v : Momentum} {g d : 𝓢(Momentum, ℂ)}

theorem vacuum_variation (X : H →L[ℂ] H) (hq : ‖Q‖ ≤ 2*√E) (hz : Q Ω = 0)
    (hc : Commute P Q) :
    ‖P (bandAct Q true X Ω)‖ ≤ 2*√E*‖P (X Ω)‖ := by
  change ‖P (rotatedAction Q true X Ω)‖ ≤ _
  rw [rotatedAction,LinearMap.smul_apply,gradedAction_odd,smul_apply,
    add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    hz,map_zero,add_zero,map_smul,norm_smul,descentPhase_norm,one_mul,
    ← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp]
  exact Q.le_of_opNorm_le hq _

variable [CompleteSpace H]

theorem vacuum_even_bound (a : RegularBand A)
    (hm : Q * V + V * Q = (2:ℂ) • L) (ht : 0 < τ)
    (hp : ∀ x, HasLineDerivAt ℝ A (translationAction L (A x)) x v)
    (hq : ‖Q‖ ≤ 2*√E) (hv : ‖V‖ ≤ 2*√E)
    (hz : Q Ω = 0) (hz' : V Ω = 0) (hc : Commute P Q) (hc' : Commute P V)
    (hd : ∀ k, d k * (⟪k,v⟫_ℝ : ℂ) = g k) :
    τ * ‖P (shellRead g τ A Ω)‖ ≤ √E *
      (‖P (shellRead d τ (fun x => bandAct V false (A x)) Ω)‖ +
       ‖P (shellRead d τ (fun x => bandAct Q false (A x)) Ω)‖) := by
  have e := congrArg (vacuumRead P Ω) (a.read_mixed hm d τ)
  rw [shell_derivative_eq a (a.derivative hm) hp ht hd,map_smul,map_smul,map_add] at e
  have b := vacuum_variation (shellRead d τ (fun x => bandAct V false (A x))) hq hz hc
  have c := vacuum_variation (shellRead d τ (fun x => bandAct Q false (A x))) hv hz' hc'
  simp only [vacuumRead_apply] at e
  have h := (norm_add_le _ _).trans (add_le_add b c)
  rw [← e,norm_smul,norm_smul,Complex.norm_ofNat,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg ht.le] at h
  linarith

theorem vacuum_even_scale (he : 0 < E) (hs : 0 < s) (j : ℝ) {x y z : ℝ}
    (h : s*E*x ≤ √E*(y+z)) :
    x / E^(j+1) ≤ (y / E^(j+1/2+1) + z / E^(j+1/2+1))/s := by
  rw [← add_div,show j+1/2+1 = j+1+1/2 by ring,Real.rpow_add he (j+1),← Real.sqrt_eq_rpow]
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg E)
  rw [← mul_assoc (√E) (√E),← sq,Real.sq_sqrt he.le] at h'
  have hu : s*x*√E ≤ y+z := by
    apply le_of_mul_le_mul_left _ he
    linarith
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ E^(j+1))]

end XuGap
