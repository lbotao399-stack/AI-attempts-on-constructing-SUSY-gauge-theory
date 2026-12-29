import XuGap.ActualCommonGraphMove
import XuGap.ActualSectorsSameRead
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
    S.translate y (A.val.act v)=B.val.act (S.translate y v))

include hDense hGround hAtom in
theorem actualCommonGraph_smooth (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (v:S.resolution.smooth):X (v:H)∈S.resolution.smooth:=by
  intro m
  obtain ⟨C,hC⟩:=v.property m
  refine ⟨‖X‖*C,fun j=>?_⟩
  have hc : Commute X (S.resolution.band j):=
    actualSectorsReadComm S X (actualCommonGraph_U F hDense hGround hAtom X hX) (slice_bounded j)
  rw [←ContinuousLinearMap.mul_apply,←hc.eq,ContinuousLinearMap.mul_apply]
  calc
    _≤(1+(j:ℝ))^m*(‖X‖*‖S.resolution.band j v‖):=
      mul_le_mul_of_nonneg_left (X.le_opNorm _) (by positivity)
    _=‖X‖*((1+(j:ℝ))^m*‖S.resolution.band j v‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (hC j) (norm_nonneg _)

include hDense hGround hAtom in
theorem actualCommonGraph_atom (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (A:F.fields univ) (v:S.resolution.smooth):
    X (A.val.act v:H)=(A.val.act ⟨X v,actualCommonGraph_smooth F hDense hGround hAtom X hX v⟩:H):=by
  let w:S.resolution.smooth:=⟨X v,actualCommonGraph_smooth F hDense hGround hAtom X hX v⟩
  change X (A.val.act v:H)=(A.val.act w:H)
  apply sub_eq_zero.mp
  apply actualSectorsWord_innerDetect F hDense
  intro q
  have e:=actualSectorsAtom_weakComm F X hX A (F.word q) v
  have h:=congrArg conj (A.val.formal w (F.word q))
  simp only [inner_conj_symm] at h
  change ⟪(F.word q:H),(A.val.act w:H)⟫_ℂ=
    ⟪(A.val.back (F.word q):H),X (v:H)⟫_ℂ at h
  rw [inner_sub_right,e,←h,sub_self]

#print axioms XuGap.actualCommonGraph_smooth
#print axioms XuGap.actualCommonGraph_atom
end XuGap
