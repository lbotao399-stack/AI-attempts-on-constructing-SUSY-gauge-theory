import XuGap.ActualCompactTestDetection
noncomputable section
open Set MeasureTheory Filter
namespace XuGap

theorem actualDiagonalCompact_equal (a b:Momentum→ℂ)
    (ha:Continuous a) (hb:Continuous b)
    (h:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
      (∫ y,f y*a y)=(∫ y,f y*b y))
    (hint:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
      Integrable (fun x=>f x*a x) ∧ Integrable (fun x=>f x*b x)) (x:Momentum):
    a x=b x:=by
  apply sub_eq_zero.mp
  apply actualCompactTest_detect (a-b) (ha.sub hb)
  intro f hf
  have ⟨hi,hj⟩:=hint f hf
  change (∫ y,f y*(a y-b y))=0
  simp_rw [mul_sub]
  rw [integral_sub hi hj,h f hf,sub_self]

#print axioms XuGap.actualDiagonalCompact_equal
end XuGap
