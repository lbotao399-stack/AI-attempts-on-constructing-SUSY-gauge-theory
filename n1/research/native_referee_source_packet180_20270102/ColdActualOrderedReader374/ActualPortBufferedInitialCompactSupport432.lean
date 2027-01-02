import ActualPortBufferedSmearedBandRoster432
import ActualPortBufferedCompactCollar432
/-! The actual smeared coarse original complete word has its genuine
physical opposite-band support if each test has a strict compact
collar and the lattice spacing pays the actual four-link visit.
No test coefficient or independent support callback. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Skye YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Buffered YM.RG Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1100000
variable {m B:Side}
local notation "N"=>CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]{k:ℕ}
theorem actualPortBufferedInitialCompactSupport432(X:Sheen m B)(o:Site N)(t:E)(a ε:ℝ)(ha:0<a)(he:0<ε)
    (w:ℕ)(hroom:a*(w+5:ℕ)≤2*ε)
    (ord:Site N×ActualPortFieldLight432→Lattice.Order)(d:Site N)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (hZ:∀f g,actualPortFieldOdd432 f≠actualPortFieldOdd432 g→Z f g=0)
    (l:Fin k→ActualPortFieldLight432)(f:Fin k→ActualPortSpace432→ℂ)
    (hc:∀(i:Fin k)(x:Site N),f i (actualPortPositionPrefix432 a x)≠0→
      -(a*(N).val)/2+ε<a*(x 3).valMinAbs ∧ a*(x 3).valMinAbs< -ε):
    AtSupport (actualPortBufferedLabelParity432 (List.ofFn l)) (band N 3 ((N).val:ℤ) w)
      (actualPortBufferedInitialSmearedMark432 X o t a ord d Z l f):=by
  apply actualPortBufferedInitialSmearedSupport432 X o t a ha ord d Z hZ l f
  intro x hx
  apply actualPortBufferedWordBandRoster432
  intro p hp
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
  have hp':f i (actualPortPositionPrefix432 a (x i))≠0:=by
    intro h
    apply hx
    unfold actualPortBufferedInitialSmearCoeff432
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h,mul_zero]
  obtain ⟨hl,hr⟩:=hc i (x i) hp'
  exact actualPortBufferedCompactCollarNode432 N a ε ha he w hroom (x i) hl hr
end
end Paper
#print axioms Paper.actualPortBufferedInitialCompactSupport432
