import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Proof-only comparison with an auxiliary extracted scalar. The actual
A-compensated microscopic columns use the SAME normalization. -/
namespace XuGap
noncomputable section

theorem originalSameCompensatedRead944 (uP comp I : ℝ) :
    Real.exp (-comp)*I=Real.exp (uP-comp)*(Real.exp (-uP)*I):=by
  rw [←mul_assoc,←Real.exp_add,show uP-comp + -uP = -comp by ring]

theorem originalSameCompensatedBounds944 (uP comp I a b C:ℝ)
    (h:|uP-comp| ≤C) (ha:0≤a)
    (hlo:a≤Real.exp (-uP)*I) (hhi:Real.exp (-uP)*I≤b):
    Real.exp (-C)*a≤Real.exp (-comp)*I ∧
      Real.exp (-comp)*I≤Real.exp C*b:=by
  obtain ⟨hl,hu⟩:=abs_le.mp h
  have hb:0≤b:=ha.trans (hlo.trans hhi)
  have hi:0≤Real.exp (-uP)*I:=ha.trans hlo
  rw [originalSameCompensatedRead944 uP comp I]
  exact ⟨mul_le_mul (Real.exp_le_exp.mpr hl) hlo ha (Real.exp_nonneg _),
    mul_le_mul (Real.exp_le_exp.mpr hu) hhi hi (Real.exp_nonneg _)⟩

theorem originalSameCompensatedRatio944 (comp marked empty : ℝ) :
    (Real.exp (-comp)*marked)/(Real.exp (-comp)*empty)=marked/empty:=
  mul_div_mul_left _ _ (Real.exp_pos _).ne'

theorem originalSameCompensatedPair944 (uP comp I J a b c d C:ℝ)
    (h:|uP-comp| ≤C) (ha:0 < a) (hc:0 < c)
    (hi:a≤Real.exp (-uP)*I ∧ Real.exp (-uP)*I≤b)
    (hj:c≤Real.exp (-uP)*J ∧ Real.exp (-uP)*J≤d):
    0 < Real.exp (-comp)*I ∧ 0 < Real.exp (-comp)*J ∧
      Real.exp (-C)*a≤Real.exp (-comp)*I ∧
      Real.exp (-comp)*I≤Real.exp C*b ∧
      Real.exp (-C)*c≤Real.exp (-comp)*J ∧
      Real.exp (-comp)*J≤Real.exp C*d :=by
  have i:=originalSameCompensatedBounds944 uP comp I a b C h ha.le hi.1 hi.2
  have j:=originalSameCompensatedBounds944 uP comp J c d C h hc.le hj.1 hj.2
  exact ⟨(mul_pos (Real.exp_pos _) ha).trans_le i.1,
    (mul_pos (Real.exp_pos _) hc).trans_le j.1,i.1,i.2,j.1,j.2⟩

#print axioms originalSameCompensatedRead944
#print axioms originalSameCompensatedBounds944
#print axioms originalSameCompensatedRatio944
#print axioms originalSameCompensatedPair944
end
end XuGap
