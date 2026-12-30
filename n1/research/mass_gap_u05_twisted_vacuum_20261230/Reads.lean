import TwistedVacuum.Halves

/-! Interior, normal and transverse link values of the pasted configuration. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


theorem paste_pos (U V : Config n) (h : low a x) (s : ¬ (μ = a ∧ border a x)) :
    paste a U V (x,μ) = U (x,μ) := by
  simp only [paste,clear,stitch,inside,hinge,if_neg s,if_pos h]

theorem paste_neg (U V : Config n) (h : ¬ low a x) (s : ¬ (μ = a ∧ border a x)) :
    paste a U V (x,μ) = mirror a V (x,μ) := by
  simp only [paste,clear,stitch,inside,hinge,if_neg s,if_neg h]

theorem paste_border (U V : Config n) (h : border a x) : paste a U V (x,a) = 1 := by
  simp [paste,clear,stitch,hinge,h]

theorem paste_tangent (U V : Config n) (a : Fin 4) (x : Site n) (e : μ ≠ a) :
    paste a U V (x,μ) = if low a x then U (x,μ) else V (reflect a x,μ) := by
  simp [paste,clear,stitch,inside,hinge,e,mirror_tangent _ _ _ e]

theorem transverse_low (x : Site n) (e : μ ≠ a) :
    low a (advance x μ) ↔ low a x := by
  simp only [low,advance_coord_other _ _ _ e]

theorem transverse_border (x : Site n) (e : μ ≠ a) :
    border a (advance x μ) ↔ border a x := by
  simp only [border,middle,last,advance_coord_other _ _ _ e]

omit [NeZero n] in
theorem glue_erase (S : Axes) (x : Site n) (e : μ ≠ a) :
    glue (S.erase a) x μ = glue S x μ := by
  simp [glue,e]

omit [NeZero n] in
theorem glue_reflect (S : Axes) (x : Site n) (e : μ ≠ a) :
    glue (S.erase a) (reflect a x) μ = glue S x μ := by
  rw [glue_erase S _ e]
  simp only [glue,coord_reflect,if_neg e.symm]

theorem glue_back (S : Axes) (x : Site n) (e : μ ≠ a) :
    glue (S.erase a) (back a x) μ = glue S x μ := by
  rw [back,glue_reflect S _ e,glue_other _ _ e.symm]

theorem back_transverse (x : Site n) (e : μ ≠ a) :
    back a (advance x μ) = advance (back a x) μ := by
  rw [back,advance_comm x μ a,reflect_transverse _ e.symm]
  rfl

#print axioms TwistedVacuum.paste_pos
#print axioms TwistedVacuum.paste_neg
#print axioms TwistedVacuum.paste_border
#print axioms TwistedVacuum.paste_tangent
#print axioms TwistedVacuum.transverse_low
#print axioms TwistedVacuum.transverse_border
#print axioms TwistedVacuum.glue_erase
#print axioms TwistedVacuum.glue_reflect
#print axioms TwistedVacuum.glue_back
#print axioms TwistedVacuum.back_transverse

end TwistedVacuum
end
