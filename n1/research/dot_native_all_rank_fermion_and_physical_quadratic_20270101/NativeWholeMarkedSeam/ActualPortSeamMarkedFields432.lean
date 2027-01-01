import ActualPortSeamBerezin432
import ActualPortMarkedBilinearLiteral432

/-! AP seam transformation of the literal marked local fields. The
bilinear and contact are invariant; an odd Fλ field picks up exactly
its site sign. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortSeamMarkedBilinear432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (d x:Site N)(C:Op SpinIdx)(K:Op (Fin 3)):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortMarkedBilinearLight432 N x C K)=
      actualPortMarkedBilinearLight432 N x C K := by
  rw [actualPortMarkedBilinearLiteral432]
  simp only [map_sub,map_nsmul,map_one,map_sum,map_smul,map_mul,
    actualPortSeamGenerator432,smul_mul_smul_comm,
    actualPortSeamSiteSignSquare432,one_smul]

theorem actualPortSeamMarkedStrength432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (d x:Site N)(s:SpinIdx)(b:Fin 3→ℂ):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (∑ a:Fin 3,b a • actualPortGrassGen432 (x,s,a))=
      actualPortSeamSiteSign432 d x • (∑ a:Fin 3,b a • actualPortGrassGen432 (x,s,a)) := by
  simp only [map_sum,map_smul,actualPortSeamGenerator432,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _=>smul_comm _ _ _

theorem actualPortSeamNativeField432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (d x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortLocalNativeField432 U x l)=
      (match l with
        | .bilinear _=> (1:ℂ)
        | .strength _ _ _=>actualPortSeamSiteSign432 d x) • actualPortLocalNativeField432 U x l := by
  cases l with
  | bilinear u=>
    simp only [one_smul,actualPortLocalNativeField432]
    exact actualPortSeamMarkedBilinear432 N d x _ _
  | strength rho sigma s=>
    exact actualPortSeamMarkedStrength432 N d x s _

def actualPortFieldOdd432 : ActualPortFieldLight432→Bool
  | .bilinear _=>false
  | .strength _ _ _=>true

def actualPortSeamFieldSign432 {N:Side}(d x:Site N)(l:ActualPortFieldLight432):ℂ :=
  if actualPortFieldOdd432 l then actualPortSeamSiteSign432 d x else 1

theorem actualPortSeamNativeFieldSign432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (d x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortLocalNativeField432 U x l)=
    actualPortSeamFieldSign432 d x l • actualPortLocalNativeField432 U x l := by
  cases l <;> exact actualPortSeamNativeField432 U d x _

theorem actualPortSeamMixedLocal432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (d x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (∑ m,Z l m • actualPortLocalNativeField432 U x m)=
    actualPortSeamFieldSign432 d x l • (∑ m,Z l m • actualPortLocalNativeField432 U x m) := by
  simp only [map_sum,map_smul,actualPortSeamNativeFieldSign432,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h:actualPortFieldOdd432 l=actualPortFieldOdd432 m
  · simp only [actualPortSeamFieldSign432,h,mul_comm]
  · simp [hZ l m h]

theorem actualPortSeamWholeMarkedWord432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (d:Site N)(w:List (Site N×ActualPortFieldLight432)):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortNativeWord432 U Z w)=
    (w.map fun e=>actualPortSeamFieldSign432 d e.1 e.2).prod • actualPortNativeWord432 U Z w := by
  unfold actualPortNativeWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,actualPortSeamMixedLocal432 U Z hZ,ih,smul_mul_smul_comm]

end
end Paper
#print axioms Paper.actualPortSeamMarkedBilinear432
#print axioms Paper.actualPortSeamMarkedStrength432
#print axioms Paper.actualPortSeamNativeField432

#print axioms Paper.actualPortSeamWholeMarkedWord432
