import ActualPortTargetPackedNamedIntegralInference432
/-! Same literal actual raw physical named PRE scalar equality in
both marked and empty integrals, totalized normalized congruence.
The fixed Wilson weight and U-dependent mark are unchanged. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedNamedRatioInference432(β rCut:ℝ)(d:Site N)(u:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  congrArg₂ (fun a b:ℂ=>a/b)
    (actualPortTargetPackedNamedIntegralInference432 β rCut d u O)
    (actualPortTargetPackedNamedIntegralInference432 β rCut d u (fun _=>1))
end
end Paper
#print axioms Paper.actualPortTargetPackedNamedRatioInference432
