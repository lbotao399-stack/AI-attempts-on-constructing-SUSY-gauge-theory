import BoundaryWords.Bands

/-! A k-step neighbourhood of a band is contained in the band with width increased by k. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {l : ℕ}

theorem hop_reverse (p : oneHop x y) : oneHop y x := by
  rcases p with rfl | ⟨μ,h|h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨μ,Or.inr h⟩
  · exact Or.inr ⟨μ,Or.inl h⟩

theorem hop_reflect (p : oneHop x y) (a : Fin 4) : oneHop (reflect a x) (reflect a y) := by
  rcases p with rfl | ⟨μ,h|h⟩
  · exact Or.inl rfl
  · by_cases e : μ = a
    · subst μ
      exact Or.inr ⟨a,Or.inr ((backward_reflect a y x).mpr h)⟩
    · exact Or.inr ⟨μ,Or.inl ((forward_reflect e x y).mpr h)⟩
  · by_cases e : μ = a
    · subst μ
      exact Or.inr ⟨a,Or.inl ((backward_reflect a x y).mpr h)⟩
    · exact Or.inr ⟨μ,Or.inr ((forward_reflect e y x).mpr h)⟩

theorem edge_hop (h : interfaceSite a k x) (e : oneHop x y) : interfaceSite a (k+1) y :=
  ⟨fun b => h.1 (inner_step b (hop_reverse e)),
    fun b => h.2 (inner_step b (hop_reflect (hop_reverse e) a))⟩

theorem edge_reaches (h : interfaceSite a k x) (p : reaches l x y) :
    interfaceSite a (k+l) y := by
  induction l generalizing k x with
  | zero =>
    change x = y at p
    exact p ▸ h
  | succ l ih =>
    obtain ⟨z,e,t⟩ := p
    rw [show k+(l+1) = k+1+l by omega]
    exact ih (edge_hop h e) t

omit [NeZero n] in
theorem edge_wider (h : interfaceSite a k x) (hkl : k ≤ l) : interfaceSite a l x := by
  unfold interfaceSite inner at *
  omega

#print axioms BoundaryWords.hop_reverse
#print axioms BoundaryWords.hop_reflect
#print axioms BoundaryWords.edge_hop
#print axioms BoundaryWords.edge_reaches
#print axioms BoundaryWords.edge_wider

end BoundaryWords
end
