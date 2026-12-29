import XuGap.OriginalRNOriginalGradeColumn851
namespace XuGap
noncomputable section
open Set
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {S:UnitResolution H} {T:UnitResolution K}
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (G:Grading S.smooth) (t:K→L[ℂ]K)
  (hT:OriginalRNReadEq851 B R G.sign t)
  (hBand:∀ j,OriginalRNReadEq851 B R (S.band j) (T.band j))
  (hComm:∀ j,Commute G.sign (S.band j))

include hMul hP hSmul hS hT hBand hComm in
theorem originalRNSelectedGradeComm851 (j:ℕ):Commute t (T.band j):=by
  change t*T.band j=T.band j*t
  simpa only [one_smul] using originalRNReadEq_commuteScalar851 B R hMul hP hSmul hS hT (hBand j) 1
    (by rw [one_smul];exact (hComm j).eq)

include hMul hP hT in
theorem originalRNSelectedGradeInv851 (hOne:OriginalRNReadEq851 B R 1 1) (v:K):t (t v)=v:=by
  have h2:G.sign*G.sign=1:=by ext x;exact G.involution x
  have hs:=originalRNReadEq_mul851 B R hMul hP hT hT
  rw [h2] at hs
  obtain ⟨h1,hx⟩:=hOne
  obtain ⟨h1',hx'⟩:=hs
  exact congrArg (fun E:K→L[ℂ]K=>E v) (hx'.symm.trans hx)

include hMul hP hSmul hS hT hComm in
theorem originalRNSelectedFieldGrade851 (A:ActualRNFullFieldRegister S) (a:ActualRNFullFieldRegister T)
    (hRead:∀ j,OriginalRNReadEq851 B R (A.cols j) (a.cols j))
    (hRight:∀ j,A.cols j*S.band j=A.cols j) (b:Bool)
    (hAct:∀ v:S.smooth,(A.act (G.core v):H)=G.output b (A.act v)) (j:ℕ):
    a.cols j*t=actualRNFieldParityScalar b•(t*a.cols j):=
  originalRNReadEq_commuteScalar851 B R hMul hP hSmul hS (hRead j) hT _
    (originalRNFieldColumn_hom851 G hComm A hRight b hAct j)

include hMul hP hSmul hS hT hComm in
theorem originalRNSelectedChargeGrade851 (A:ActualRNDiagonalRegister S) (a:ActualRNDiagonalRegister T)
    (hRead:∀ j,OriginalRNReadEq851 B R (A.col j) (a.col j))
    (hRight:∀ j,A.col j*S.band j=A.col j)
    (hAct:A.act*G.core=-(G.core*A.act)) (j:ℕ):
    a.col j*t=(-1:ℂ)•(t*a.col j):=
  originalRNReadEq_commuteScalar851 B R hMul hP hSmul hS (hRead j) hT _
    (originalRNChargeColumn_hom851 G hComm A hRight hAct j)

include hSmul hS in
theorem originalRNSelectedSpinScalar851 (A D:ActualRNFullFieldRegister S) (a d:ActualRNFullFieldRegister T)
    (hReadA:∀ j,OriginalRNReadEq851 B R (A.cols j) (a.cols j))
    (hReadD:∀ j,OriginalRNReadEq851 B R (D.cols j) (d.cols j))
    (hAct:A.act=actualRNFieldParityScalar b•D.act)
    (hA:∀ j,A.cols j*S.band j=A.cols j) (hD:∀ j,D.cols j*S.band j=D.cols j)
    (j:ℕ):
    a.cols j=actualRNFieldParityScalar b•d.cols j:=by
  apply originalRNReadEq_scalarIdentity851 B R hSmul hS (hReadA j) (hReadD j)
  ext v
  have h1:A.cols j (S.band j v)=A.cols j v:=congrArg (fun E:H→L[ℂ]H=>E v) (hA j)
  have h2:D.cols j (S.band j v)=D.cols j v:=congrArg (fun E:H→L[ℂ]H=>E v) (hD j)
  have hh:=congrArg (fun E:Module.End ℂ S.smooth=>(E (⟨S.band j v,S.band_smooth j v⟩:S.smooth):H)) hAct
  change (A.act ⟨S.band j v,S.band_smooth j v⟩:H)=actualRNFieldParityScalar b•(D.act ⟨S.band j v,S.band_smooth j v⟩:H) at hh
  rw [A.onBand,D.onBand,h1,h2] at hh
  exact hh

#print axioms originalRNSelectedGradeComm851
#print axioms originalRNSelectedGradeInv851
#print axioms originalRNSelectedFieldGrade851
#print axioms originalRNSelectedChargeGrade851
#print axioms originalRNSelectedSpinScalar851
end
end XuGap
