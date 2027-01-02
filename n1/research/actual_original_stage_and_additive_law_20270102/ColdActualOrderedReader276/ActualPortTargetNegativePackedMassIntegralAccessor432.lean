import ActualPortTargetNegativePackedMassIntegralInferenceOrdered432
/-! Name the exact LEFT integral of the already proved actual raw
negative-J physical mass/heat equality. This is the literal term in
p267's equality, not a choice of a new source. The right integral
is the same previously named positive packed integral. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000
def actualPortEqLeft432 {A:Type*}{a b:A} (_:a=b):A:=a
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq

def actualPortTargetNegativePackedMassIntegralAccessor432(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  actualPortEqLeft432 (actualPortTargetNegativePackedMassIntegralInferenceOrdered432 β rCut d u r O)
theorem actualPortTargetNegativePackedMassIntegralAccessor432_eq(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortTargetNegativePackedMassIntegralAccessor432 β rCut d u r O=
      actualPortNativePackedAffineHeatIntegral432 β rCut d (u/2)
        (fun U=>actualPortGrassGaussian432 (r • spin N (Fin 3) actualPortTargetChargeLight432)*O U):=by
  unfold actualPortTargetNegativePackedMassIntegralAccessor432 actualPortEqLeft432
  exact actualPortTargetNegativePackedMassIntegralInferenceOrdered432 β rCut d u r O
end
end Paper
#print axioms Paper.actualPortTargetNegativePackedMassIntegralAccessor432_eq
