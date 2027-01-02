import ActualPortTargetNegativePackedMassIntegralInference432
/-! Exact normalized same-law physical negative/positive packed phase
identity: both numerator and EMPTY heat/mass carrier integrated by
p267, totalized division congruence. No nonzero denominator assumed
or independently fitted mark. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetNegativePackedMassRatioInference432(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  congrArg₂ (fun a b:ℂ=>a/b)
    (actualPortTargetNegativePackedMassIntegralInference432 β rCut d u r O)
    (actualPortTargetNegativePackedMassIntegralInference432 β rCut d u r (fun _=>1))
end
end Paper
#print axioms Paper.actualPortTargetNegativePackedMassRatioInference432
