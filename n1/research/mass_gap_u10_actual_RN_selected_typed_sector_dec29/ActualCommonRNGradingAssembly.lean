import XuGap.ActualCommonRNCoreFieldAssembly
import XuGap.GradedNet
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H) (T:H→L[ℂ]H)
  (hInvol:∀ v,T (T v)=v)
  (hAdj:ContinuousLinearMap.adjoint T=T)
  (hComm:∀ k,Commute T (R.band k))

omit [CompleteSpace H] in
include hComm in
/-- The literal bounded original parity sign preserves the SAME rapid
submodule when its actual spectral-band commute is retained. -/
theorem actualRNGrade_preserves (v:R.smooth):T v∈R.smooth:=by
  intro r
  obtain ⟨M,hM⟩:=v.property r
  refine ⟨‖T‖*M,fun k=>?_⟩
  have hc:R.band k (T v)=T (R.band k v):=
    congrArg (fun A:H→L[ℂ]H=>A v) (hComm k).eq.symm
  rw [hc]
  refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)).trans ?_
  rw [←mul_assoc,mul_comm ((1+(k:ℝ))^r),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)

/-- Actual original parity record from the original bounded real sign,
not an independently imposed grading on the selected fiber. -/
def actualRNGrading : Grading R.smooth where
  sign:=T
  involution:=hInvol
  hermitian:=hAdj
  preserves:=actualRNGrade_preserves R T hComm

variable (C:ℕ→H→L[ℂ]H) (m:ℕ) (K:ℝ) (hK:0≤K)
  (hC:∀ j,‖C j‖≤K*(1+(j:ℝ))^m)
  (ε:ℂ) (hHom:∀ j,C j*T=ε•(T*C j))

include hComm hK hC hHom in
/-- Transport parity of the exact original full-output columns through
the convergent assembled field action. -/
theorem actualRNFieldTotal_homogeneous (v:R.smooth):
    actualRNFieldTotal R C ⟨T v,actualRNGrade_preserves R T hComm v⟩=
      ε•T (actualRNFieldTotal R C v):=by
  have hc:∀ k, R.band k (T v)=T (R.band k v):=fun k=>
    congrArg (fun A:H→L[ℂ]H=>A v) (hComm k).eq.symm
  have he:∀ j,C j (T (R.band j v))=ε•T (C j (R.band j v)):=fun j=>
    congrArg (fun A:H→L[ℂ]H=>A (R.band j v)) (hHom j)
  unfold actualRNFieldTotal
  simp only [Subtype.coe_mk,hc,he]
  rw [(T.map_tsum (actualRNFieldColumn_summable R C m K hK hC v))]
  exact ((T.summable (actualRNFieldColumn_summable R C m K hK hC v)).tsum_const_smul ε)

#print axioms XuGap.actualRNGrade_preserves
#print axioms XuGap.actualRNGrading
#print axioms XuGap.actualRNFieldTotal_homogeneous
end XuGap
