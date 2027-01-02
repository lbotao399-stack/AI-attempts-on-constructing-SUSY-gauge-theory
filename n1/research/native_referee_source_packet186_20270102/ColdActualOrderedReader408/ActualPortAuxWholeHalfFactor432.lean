import ActualPortAuxContactWordExact432
import ActualPortTargetAuxActualHalfFactor432
/-! Exact actual full canonical contact polynomial factors across the
two geometric half supports; no multiplicativity within either half,
and no independent-factor interacting measure. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset Module
noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance (i:Tx N (Fin 3)):Decidable (actualPortAuxPastIdx432 i):=by
  unfold actualPortAuxPastIdx432
  infer_instance
variable [LinearOrder (ActualPortAuxPast432 N⊕ActualPortAuxOther432 N)]
local notation "A" => -actualPortAuxPhysicalCharge432 N
local notation "C" => actualPortAuxWholeContactLinear432 A
theorem actualPortAuxWholeHalfFactor432(X Y:actualPortGrass432 (Tx N (Fin 3)))
    (hX:X∈actualPortContactSupportedAlg432 {i:Tx N (Fin 3)|¬actualPortAuxPastIdx432 i})
    (hY:Y∈actualPortContactSupportedAlg432 {i:Tx N (Fin 3)|actualPortAuxPastIdx432 i}):
    C (X*Y)=C X*C Y:=by
  change X∈Submodule.span ℂ (actualPortContactSupportedBasis432 {i:Tx N (Fin 3)|¬actualPortAuxPastIdx432 i}) at hX
  change Y∈Submodule.span ℂ (actualPortContactSupportedBasis432 {i:Tx N (Fin 3)|actualPortAuxPastIdx432 i}) at hY
  apply Submodule.span_induction₂ (p:=fun X Y _ _=>C (X*Y)=C X*C Y) _ _ _ _ _ _ _ hX hY
  · intro X Y hX hY
    rcases hX with ⟨s,hs,rfl⟩
    rcases hY with ⟨t,ht,rfl⟩
    rw [actualPortContactBasisWordEq432,actualPortContactBasisWordEq432]
    have hxy:actualPortGrassWord432 (actualPortContactBasisWord432 s)*actualPortGrassWord432 (actualPortContactBasisWord432 t)=
        actualPortGrassWord432 (actualPortContactBasisWord432 s++actualPortContactBasisWord432 t):=by
      simp [actualPortGrassWord432,List.map_append,List.prod_append]
    rw [hxy]
    change actualPortAuxWholeContactPoly432 A _=actualPortAuxWholeContactPoly432 A _*actualPortAuxWholeContactPoly432 A _
    simp_rw [actualPortContactWholeWord432 A actualPortAuxNegativePhysicalReference432]
    exact actualPortCenteredActualHalfContact432 1 1 _ _
      (fun i hi=>hs i ((actualPortContactBasisWordMem432 s i).mp hi))
      (fun i hi=>ht i ((actualPortContactBasisWordMem432 t i).mp hi))
  · intro X hX;simp
  · intro Y hY;simp
  · intro x y z hx hy hz h1 h2;rw [add_mul,map_add,h1,h2,map_add,add_mul]
  · intro x y z hx hy hz h1 h2;rw [mul_add,map_add,h1,h2,map_add,mul_add]
  · intro r x y hx hy h;rw [smul_mul_assoc,map_smul,h,map_smul,smul_mul_assoc]
  · intro r x y hx hy h;rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]
end
end Paper
#print axioms Paper.actualPortAuxWholeHalfFactor432
