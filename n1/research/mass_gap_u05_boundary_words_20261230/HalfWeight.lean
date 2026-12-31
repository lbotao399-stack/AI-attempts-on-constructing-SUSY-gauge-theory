import BoundaryWords.Split

/-! The real interior weight belongs to the upper half and is invariant under arbitrary link gauge changes. -/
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

theorem bulk_cont (a : Fin 4) (u : ℝ) (d : ℕ) :
    Continuous (bulk (n:=n) a u d) :=
  continuous_const.mul (modeSum_cont (deep_cont a) d)

theorem surface_cont (a : Fin 4) (u : ℝ) (d : ℕ) :
    Continuous (surface (n:=n) a u d) :=
  continuous_const.mul (modeSum_cont (edge_cont a) d)

theorem bulk_links (h : OnLinks (upper a) U V) (u : ℝ) (d : ℕ) :
    bulk a u d U = bulk a u d V := by
  simp only [bulk,modeSum,deep_links h]

theorem bulk_gauge (a : Fin 4) (g : Site n → SU2) (u : ℝ) (d : ℕ) (U : Config n) :
    bulk a u d (gauge ∅ g U) = bulk a u d U := by
  simp only [bulk,modeSum,deep_gauge]

theorem surface_gauge (a : Fin 4) (g : Site n → SU2) (u : ℝ) (d : ℕ) (U : Config n) :
    surface a u d (gauge ∅ g U) = surface a u d U := by
  simp only [surface,modeSum,edge_gauge]

theorem edge_reflect (a : Fin 4) (k : ℕ) (U : Config n) :
    edgePart a k (mirror a U) = edgePart a k U := by
  rw [edgePart,← Equiv.sum_comp (reversedAxis a),edgePart]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if interfaceSite a k (reflect a x) then modeCell k (reflect a x) (mirror a U)
    else 0) = _
  have b : interfaceSite a k (reflect a x) ↔ interfaceSite a k x := by
    simp only [interfaceSite,reflect_twice,and_comm]
  by_cases h : interfaceSite a k x
  · rw [if_pos (b.mpr h),if_pos h,mirror_cell,reflect_twice]
  · rw [if_neg (mt b.mp h),if_neg h]

theorem surface_mirror (a : Fin 4) (u : ℝ) (d : ℕ) (U : Config n) :
    surface a u d (mirror a U) = surface a u d U := by
  simp only [surface,modeSum,edge_reflect]

#print axioms BoundaryWords.bulk_cont
#print axioms BoundaryWords.surface_cont
#print axioms BoundaryWords.bulk_links
#print axioms BoundaryWords.bulk_gauge
#print axioms BoundaryWords.surface_gauge
#print axioms BoundaryWords.edge_reflect
#print axioms BoundaryWords.surface_mirror

end BoundaryWords
end
