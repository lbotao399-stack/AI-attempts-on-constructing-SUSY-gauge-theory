import MassLift.Pair
import MassLift.Kernel

/-! Close the periodic plus clause from ordinary word comparison and null transport. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IsLimitA IsLimitP SepP)
open LatticeDag.Xi (rd)
variable {s : Selection P.R} {q e : ℕ → ℕ}
variable {ω ν : LatticeGap.Xi.Word (P.limit s).T.L → ℂ}
open LatticeDag.FieldNodes
variable {E : Euclid P}

/-- PlusCarried needs only the words clause of MassZero. No hypothesis
identifies the positive- and zero-mass coefficient matrices here.
The target label V need not have any given dimension. -/
theorem carried_of_words (o : ∀ s : Selection P.R, Ordinary X s)
    (l : LatticeFacts P E) (cl : ClosedLeaves) (chosen : Chosen P E)
    (fr : FreeLimit P E) (sw : LatticeDag.Xi.SeparatedWords P E)
    (transport : LatticeDag.Xi.NullInP X) : LatticeDag.Xi.PlusCarried X := by
  intro s q e hE hq he cv V hv f g fg
  have B := built l cl chosen s
  have hω := LatticeDag.Xi.limitA sw s B hq he cv.wordsA
  have faithful := faithful_of_kernel l fr B sw hq he hω
  obtain ⟨ν,hν⟩ := LatticeDag.Xi.exists_nu B.onto cv fun u w W t hW ht =>
    LatticeDag.Xi.iterLim_of_tiny (transport s q e hE hq he cv u w W t hW ht)
      (cv.words _ ht).choose_spec
  exact carry_pair hω hν hq he (o s) faithful (Periodic.corr_label X) hv fg

theorem Aligned.carried (a : Aligned X D)
    (l : LatticeFacts P E) (cl : ClosedLeaves) (chosen : Chosen P E)
    (fr : FreeLimit P E) (sw : LatticeDag.Xi.SeparatedWords P E)
    (transport : LatticeDag.Xi.NullInP X) : LatticeDag.Xi.PlusCarried X :=
  carried_of_words a.words l cl chosen fr sw transport

#print axioms MassLift.carried_of_words
#print axioms MassLift.Aligned.carried

end MassLift
end
