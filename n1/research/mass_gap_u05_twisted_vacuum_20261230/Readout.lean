import TwistedVacuum.Inside
import TwistedVacuum.Interior
import TwistedVacuum.Cross

/-! Each pasted plaquette is an interior value or a single boundary factor. -/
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


theorem paste_off (β : ℝ) (S : Axes) (U V : Config n)
    (e : μ ≠ ν) (h : ¬ crossing a x μ ν) : cell β S (paste a U V) x μ ν =
      if low a x then cell β (S.erase a) U x μ ν
      else cell β (S.erase a) V (mate a μ ν x) μ ν := by
  by_cases m : meeting a μ ν
  · have b : ¬ border a x := fun w => h ⟨m,w⟩
    rw [mate,if_pos m]
    rcases m with rfl|rfl
    · split
      · exact cell_normal_pos β S U V e.symm b ‹_›
      · exact cell_normal_neg β S U V e.symm b ‹_›
    · split
      · rw [cell_swap,cell_normal_pos β S U V e b ‹_›,cell_swap]
      · rw [cell_swap,cell_normal_neg β S U V e b ‹_›,cell_swap]
  · rw [mate,if_neg m]
    exact cell_tangent β S U V x (fun h => m (Or.inl h)) (fun h => m (Or.inr h))

theorem paste_boundary (hn : EvenBox n) (β : ℝ) (S : Axes) (U V : Config n)
    (e : ν ≠ a) (h : border a x) :
    cell β S (paste a U V) x a ν =
      face β (U (if last a x then advance x a else x,ν))
        (glue S x a (V (if last a x then advance x a else x,ν))) := by
  by_cases t : last a x
  · rw [if_pos t]
    exact cross_last hn β S U V e t
  · rw [if_neg t,glue_plain t]
    exact cross_middle hn β S U V e (h.resolve_right t)

theorem paste_on (hn : EvenBox n) (β : ℝ) (S : Axes) (U V : Config n)
    (e : μ ≠ ν) (h : crossing a x μ ν) :
    cell β S (paste a U V) x μ ν =
      face β (board a U x μ ν) (rotate a S (board a V) x μ ν) := by
  unfold rotate board
  rcases h.1 with rfl|rfl
  · rw [if_pos rfl]
    exact paste_boundary hn β S U V e.symm h.2
  · rw [if_neg e,cell_swap]
    exact paste_boundary hn β S U V e h.2

#print axioms TwistedVacuum.paste_off
#print axioms TwistedVacuum.paste_boundary
#print axioms TwistedVacuum.paste_on

end TwistedVacuum
end
