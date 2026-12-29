import XuGap.OriginalRNClosureGrade851
import XuGap.ActualCommonRNNormWardBand
namespace XuGap
noncomputable section
open scoped InnerProductSpace
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:UnitResolution H} (G:Grading S.smooth) (hComm:∀ j,Commute G.sign (S.band j))

include hComm in
theorem originalRNFieldColumn_hom851 (A:ActualRNFullFieldRegister S)
   (hRight:∀ j,A.cols j*S.band j=A.cols j) (b:Bool)
   (hAct:∀ v:S.smooth,(A.act (G.core v):H)=G.output b (A.act v)) (j:ℕ):
   A.cols j*G.sign=actualRNFieldParityScalar b•(G.sign*A.cols j):=by
  ext v
  have hA:A.cols j (S.band j v)=A.cols j v:=
    congrArg (fun T:H→L[ℂ]H=>T v) (hRight j)
  have hB:A.cols j (S.band j (G.sign v))=A.cols j (G.sign v):=
    congrArg (fun T:H→L[ℂ]H=>T (G.sign v)) (hRight j)
  have hC:S.band j (G.sign v)=G.sign (S.band j v):=
    congrArg (fun T:H→L[ℂ]H=>T v) (hComm j).eq.symm
  have hV:G.core ⟨S.band j v,S.band_smooth j v⟩=⟨S.band j (G.sign v),S.band_smooth j (G.sign v)⟩:=by
    apply Subtype.ext
    exact hC.symm
  have hh:=hAct ⟨S.band j v,S.band_smooth j v⟩
  rw [hV,A.onBand,A.onBand,hA,hB] at hh
  cases b <;> simpa [Grading.output,actualRNFieldParityScalar] using hh

include hComm in
theorem originalRNChargeColumn_hom851 (A:ActualRNDiagonalRegister S)
   (hRight:∀ j,A.col j*S.band j=A.col j)
   (hAct:A.act*G.core=-(G.core*A.act)) (j:ℕ):
   A.col j*G.sign=(-1:ℂ)•(G.sign*A.col j):=by
  ext v
  have hA:A.col j (S.band j v)=A.col j v:=
    congrArg (fun T:H→L[ℂ]H=>T v) (hRight j)
  have hB:A.col j (S.band j (G.sign v))=A.col j (G.sign v):=
    congrArg (fun T:H→L[ℂ]H=>T (G.sign v)) (hRight j)
  have hC:S.band j (G.sign v)=G.sign (S.band j v):=
    congrArg (fun T:H→L[ℂ]H=>T v) (hComm j).eq.symm
  have hV:G.core ⟨S.band j v,S.band_smooth j v⟩=⟨S.band j (G.sign v),S.band_smooth j (G.sign v)⟩:=by
    apply Subtype.ext
    exact hC.symm
  have hh:=congrArg (fun E:Module.End ℂ S.smooth=>(E (⟨S.band j v,S.band_smooth j v⟩:S.smooth):H)) hAct
  change (A.act (G.core ⟨S.band j v,S.band_smooth j v⟩):H)=-(G.sign (A.act ⟨S.band j v,S.band_smooth j v⟩)) at hh
  rw [hV,A.onBand,A.onBand,hA,hB] at hh
  simpa using hh

#print axioms originalRNFieldColumn_hom851
#print axioms originalRNChargeColumn_hom851
end
end XuGap
