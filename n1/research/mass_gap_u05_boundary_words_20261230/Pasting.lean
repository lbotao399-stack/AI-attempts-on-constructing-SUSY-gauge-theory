import BoundaryWords.SeamMap

/-! Interchanging the two gauge-fixed half configurations is the exact link mirror, also on the two hinge planes. -/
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

theorem paste_axis (hn : EvenBox n) (a : Fin 4) (U V : Config n) (x : Site n) :
    mirror a (paste a U V) (x,a) = paste a V U (x,a) := by
  rw [mirror_normal]
  by_cases b : border a x
  · rw [back_border hn b,paste_border U V b,paste_border V U b,inv_one]
  have t := back_inside hn b
  by_cases l : low a x
  · rw [paste_pos V U l (fun z => b z.2),paste_neg U V (mt t.2.mp (not_not.mpr l))
      (fun z => t.1 z.2),mirror_normal,back_twice,inv_inv]
  · rw [paste_neg V U l (fun z => b z.2),paste_pos U V (t.2.mpr l) (fun z => t.1 z.2),
      mirror_normal]

theorem paste_swap (hn : EvenBox n) (a : Fin 4) (U V : Config n) :
    mirror a (paste a U V) = paste a V U := by
  funext e
  rcases e with ⟨x,μ⟩
  by_cases h : μ = a
  · subst μ
    exact paste_axis hn _ _ _ _
  · rw [mirror_tangent a _ _ h,paste_tangent _ _ _ _ h,paste_tangent _ _ _ _ h,
      reflect_twice]
    by_cases b : low a x
    · rw [if_pos b,if_neg (reflected_high hn b)]
    · rw [if_neg b,if_pos ((opposite hn a x).mpr b)]

#print axioms BoundaryWords.paste_axis
#print axioms BoundaryWords.paste_swap

end BoundaryWords
end
