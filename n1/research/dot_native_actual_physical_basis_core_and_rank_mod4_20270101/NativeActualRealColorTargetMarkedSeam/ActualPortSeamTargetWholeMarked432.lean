import ActualPortSeamWholeMarkedBerezin432

/-! The exact same AP seam transformation for the literal physical
real-color target word (as opposed to the already proven symmetric
native color word). The scalar site sign acts identically on every
color component. No change of gauge field or marking matrix. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPortSeamTargetFieldSign432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (V:TargetNativeGaugeField (N*2))(d x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortLocalTargetField432 V x l)=
    actualPortSeamFieldSign432 d x l • actualPortLocalTargetField432 V x l:=by
  cases l with
  | bilinear u=>
    have h : (false:Bool)≠true := by decide
    simp only [actualPortLocalTargetField432,actualPortSeamFieldSign432,actualPortFieldOdd432,if_neg h,one_smul]
    exact actualPortSeamMarkedBilinear432 N d x _ _
  | strength rho sigma alpha=>
    simp only [actualPortLocalTargetField432,actualPortSeamFieldSign432,actualPortFieldOdd432,if_true]
    exact actualPortSeamMarkedStrength432 N d x _ _

theorem actualPortSeamTargetMixedLocal432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (d x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (∑ m,Z l m • actualPortLocalTargetField432 V x m)=
      actualPortSeamFieldSign432 d x l • (∑ m,Z l m • actualPortLocalTargetField432 V x m):=by
  simp only [map_sum,map_smul,actualPortSeamTargetFieldSign432,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h:actualPortFieldOdd432 l=actualPortFieldOdd432 m
  · simp only [actualPortSeamFieldSign432,h,mul_comm]
  · simp [hZ l m h]

theorem actualPortSeamTargetWholeWord432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (d:Site N)(w:List (Site N×ActualPortFieldLight432)):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
      (actualPortTargetWord432 V Z w)=
      (w.map fun e=>actualPortSeamFieldSign432 d e.1 e.2).prod • actualPortTargetWord432 V Z w:=by
  unfold actualPortTargetWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,actualPortSeamTargetMixedLocal432 V Z hZ,ih,smul_mul_smul_comm]

theorem actualPortSeamTargetWholeMarkedBerezin432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    {K:Type*}[Group K](R:K→*UNI (Fin 3))(W:RLink N K)
    (V:TargetNativeGaugeField (N*2))
    (C:Op SpinIdx)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀ l m,actualPortFieldOdd432 l≠actualPortFieldOdd432 m→Z l m=0)
    (d:Site N)(w:List (Site N×ActualPortFieldLight432))
    (h:Safe (frame R W (anticut N)).H):
    (w.map fun e=>actualPortSeamFieldSign432 d e.1 e.2).prod *
      actualPortBerezinLight432
        (actualPortGrassGaussian432 (spin N (Fin 3) C*(frame R W d).overlap)*
          actualPortTargetWord432 V Z w)=
      actualPortBerezinLight432
        (actualPortGrassGaussian432 (spin N (Fin 3) C*(frame R W (anticut N)).overlap)*
          actualPortTargetWord432 V Z w):=by
  have he:=actualPortSeamChargedBerezin432 d R W C h (actualPortTargetWord432 V Z w)
  rw [actualPortSeamTargetWholeWord432 V Z hZ d w,mul_smul_comm,map_smul,smul_eq_mul] at he
  exact he

end
end Paper
#print axioms Paper.actualPortSeamTargetFieldSign432
#print axioms Paper.actualPortSeamTargetMixedLocal432
#print axioms Paper.actualPortSeamTargetWholeWord432
#print axioms Paper.actualPortSeamTargetWholeMarkedBerezin432
