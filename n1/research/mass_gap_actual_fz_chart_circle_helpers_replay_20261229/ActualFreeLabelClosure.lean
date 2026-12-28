import XuGap.ActualFreePointWard
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H}
/-- The actual complete original local classes are closed under finite homogeneous linear combinations.
This records the actual label registration, not an extra operator bound. -/
structure ActualFreeLabelClosure (F:ContinuumFields S.resolution ι) where
  label:Bool→(ι→₀ ℂ)→ι
  parity:∀ p v,F.parity (label p v)=p
  read:∀ p v (f:OriginalRealCompactTest),
    actualFreePointSmear F f p v=(F.smear (label p v) f.val).act

variable {W:Type*} [AddCommGroup W] [Module ℂ W]
/-- The one original common class in each parity, including the tagged zero. -/
def actualTaggedClassSum (p:Bool):((Bool×W)→₀ ℂ)→ₗ[ℂ] W:=
  Finsupp.linearCombination ℂ (fun i=>if i.1=p then i.2 else 0)

/-- The full tagged common class roster carries the needed label closure automatically.
The input is only the original physical read's field-class linearity and its parity tag. -/
def ActualFreeLabelClosure.fromTagged
    (F:ContinuumFields S.resolution (Bool×W))
    (hParity:∀ i,F.parity i=i.1)
    (R:OriginalRealCompactTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
    (hRead:∀ f p w,R f p w=(F.smear (p,w) f.val).act):ActualFreeLabelClosure F where
  label p v:=(p,actualTaggedClassSum p v)
  parity p v:=hParity _
  read p v f:=by
    have e : actualFreePointSmear F f p=(R f p).comp (actualTaggedClassSum p):=by
      apply Finsupp.lhom_ext
      intro i c
      rw [actualFreePointSmear,Finsupp.linearCombination_single,LinearMap.comp_apply,
        actualTaggedClassSum,Finsupp.linearCombination_single,map_smul,hParity]
      by_cases h:i.1=p
      · have hi : (p,i.2)=i := Prod.ext h.symm rfl
        simp only [if_pos h,hRead,hi]
      · simp [h]
    rw [e,LinearMap.comp_apply,hRead]
#print axioms XuGap.ActualFreeLabelClosure.fromTagged
end XuGap
