import SorMove

/-!
# All six strict time inequalities, including the central gap
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {r d : ℝ} {w : Window} {m : ℕ}

theorem ordered_two (hr : 0 < r) (f : Probe w) : TimeOrdered (twice r f) := by
  refine pair_ordered (move_compact hr _ (theta_compact f.compact))
    (move_compact hr _ f.compact) fun x hx y hy => ?_
  apply lt_of_mul_lt_mul_left _ (inv_pos.mpr hr).le
  linarith [(reflects_in hr 0 f hx).1,(moves_in hr 0 f hy).1,w.pos]

theorem ordered_four (hr : 0 < r) (hd : w.hi < d) (f g : Probe w) :
    TimeOrdered (timesFour r d f g) := by
  constructor
  · intro i
    fin_cases i
    · exact move_compact hr _ (theta_compact f.compact)
    · exact move_compact hr _ f.compact
    · exact move_compact hr _ (theta_compact g.compact)
    · exact move_compact hr _ g.compact
  intro i j hij x hx y hy
  apply lt_of_mul_lt_mul_left _ (inv_pos.mpr hr).le
  have p := w.pos
  have k := w.bound
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · linarith only [p,(reflects_in hr (-d) f hx).1,(moves_in hr (-d) f hy).1]
  · linarith only [p,k,hd,(reflects_in hr (-d) f hx).1,(reflects_in hr d g hy).2]
  · linarith only [p,k,hd,(reflects_in hr (-d) f hx).1,(moves_in hr d g hy).1]
  · linarith only [hd,(moves_in hr (-d) f hx).2,(reflects_in hr d g hy).2]
  · linarith only [p,k,hd,(moves_in hr (-d) f hx).2,(moves_in hr d g hy).1]
  · linarith only [p,(reflects_in hr d g hx).1,(moves_in hr d g hy).1]

theorem ordered : OrderedClaim := fun hr hd f g =>
  ⟨ordered_two hr f,ordered_four hr hd f g⟩

#print axioms SmoothProfiles.ordered_two
#print axioms SmoothProfiles.ordered_four
#print axioms SmoothProfiles.ordered
end SmoothProfiles
