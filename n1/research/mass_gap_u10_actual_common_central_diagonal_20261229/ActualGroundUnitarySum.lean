import XuGap.ActualGroundUnitaryGram
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Finset
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

theorem actualGroundUnitary_sumGram (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    {I K:Type*} (s:Finset I) (t:Finset K)
    (l:I→List (ActualGroundAtom F)) (q:K→List (ActualGroundAtom F))
    (a:I→ℂ) (b:K→ℂ) (u v:H):
    ⟪∑ i∈s,a i•actualGroundAtomColumn (l i) (Z u),
      ∑ j∈t,b j•actualGroundAtomColumn (q j) (Z v)⟫_ℂ=
    ⟪∑ i∈s,a i•actualGroundAtomColumn (l i) u,
      ∑ j∈t,b j•actualGroundAtomColumn (q j) v⟫_ℂ:=by
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  simp_rw [actualGroundUnitary_gram Z hZ hComm]

theorem actualGroundUnitary_sumNorm (Z:H→L[ℂ]H)
    (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
    (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
    {I:Type*} (s:Finset I) (l:I→List (ActualGroundAtom F))
    (a:I→ℂ) (u:H):
    ‖∑ i∈s,a i•actualGroundAtomColumn (l i) (Z u)‖=
      ‖∑ i∈s,a i•actualGroundAtomColumn (l i) u‖:=by
  have h:=actualGroundUnitary_sumGram Z hZ hComm s s l l a a u u
  have h' := congrArg (RCLike.re (K := ℂ)) h
  rw [inner_self_eq_norm_sq (𝕜:=ℂ),inner_self_eq_norm_sq (𝕜:=ℂ)] at h'
  nlinarith [norm_nonneg (∑ i∈s,a i•actualGroundAtomColumn (l i) (Z u)),
    norm_nonneg (∑ i∈s,a i•actualGroundAtomColumn (l i) u)]

#print axioms XuGap.actualGroundUnitary_sumGram
#print axioms XuGap.actualGroundUnitary_sumNorm
end XuGap
