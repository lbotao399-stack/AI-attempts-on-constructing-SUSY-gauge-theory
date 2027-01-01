import ActualPortAuxFullShear432
import ActualPortMarkedPolynomialSpan432

/-! Literal one-copy physical pre-shear sigma polynomial and its exact
embedding in the doubled auxiliary exterior space. This is the same
raw bilinear (no lambda contact subtraction yet) and actual field
strength local source, not a separately defined marked target. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

def actualPortPhysicalPreSigmaLocal432(V:TargetNativeGaugeField (N*2))(x:Site N):
    ActualPortFieldLight432→actualPortGrass432 (AuxTx432 N)
  | .bilinear u=>∑ α,∑ β,∑ a:Fin 3,
    actualPortBilinearSpin432 u α β •
      (actualPortGrassGen432 (x,α,a)*actualPortGrassGen432 (x,β,a))
  | .strength ρ σ α=>∑ a:Fin 3,actualPortTargetStrengthLight432 V x ρ σ a • actualPortGrassGen432 (x,α,a)

def actualPortPhysicalPreSigmaWord432(V:TargetNativeGaugeField (N*2))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):actualPortGrass432 (AuxTx432 N):=
  (w.map fun e=>∑ l,Z e.2 l • actualPortPhysicalPreSigmaLocal432 V e.1 l).prod

theorem actualPortPhysicalPreSigmaGen432(i:AuxTx432 N):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N)) (actualPortGrassGen432 i)=
      actualPortGrassGen432 (Sum.inl i:AuxTx432 N⊕AuxTx432 N):=by
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1
  funext j
  cases j <;> simp [actualPortSigmaLinearEmb432,Pi.single_apply]

theorem actualPortPhysicalPreSigmaLocalEmb432(V:TargetNativeGaugeField (N*2))(x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N)) (actualPortPhysicalPreSigmaLocal432 V x l)=
      actualPortAuxPreLocal432 V x l:=by
  cases l <;> simp only [actualPortPhysicalPreSigmaLocal432,actualPortAuxPreLocal432,map_sum,map_smul,map_mul,
    actualPortPhysicalPreSigmaGen432]

theorem actualPortPhysicalPreSigmaWordEmb432(V:TargetNativeGaugeField (N*2))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N)) (actualPortPhysicalPreSigmaWord432 V Z w)=
      actualPortAuxPreWord432 V Z w:=by
  unfold actualPortPhysicalPreSigmaWord432 actualPortAuxPreWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,ih,map_sum,map_smul,actualPortPhysicalPreSigmaLocalEmb432]

end
end Paper
#print axioms Paper.actualPortPhysicalPreSigmaGen432
#print axioms Paper.actualPortPhysicalPreSigmaLocalEmb432
#print axioms Paper.actualPortPhysicalPreSigmaWordEmb432
