import NativeFlow.OnBox
import NativeFlow.NativeTurn

/-! The same basis at a given weight is used for the measurement test and the comparison with the polynomial in the programme. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable (H : History tr w d r q t N)
variable {D : Renormalization tr} {v : Label}

def correct (D : Renormalization tr) (i : ℕ) : Prop :=
  ∀ k, Fits H D i (roster d k)

theorem local_basis :
    correct H D i ↔ ∀ x, WeightTurn.PureWeight d x → Fits H D i x := by
  refine ⟨fun h x e => ?_,fun h k => h _ (roster_pure d k)⟩
  have a : Space d ≤ (NullTwist.kernelAt tr i N).comap (difference H D) := by
    rw [← exact_span,Submodule.span_le]
    rintro _ ⟨k,rfl⟩
    exact h k
  exact a ((pure_iff d x).mp e)

theorem exact_error (h : H.rotates) (p : WeightTurn.PureWeight d v) :
    WeightTurn.discrepancy D v =
      familyQuarter (difference H D v) - difference H D (lQuarter v) := by
  have e : familyQuarter (repeatRow (H.native v)) = repeatRow (H.native (lQuarter v)) := by
    funext a b
    ext1 γ
    rw [family_at]
    exact H.symmetry h p _
  change familyQuarter (fam D v) - fam D (lQuarter v) =
    familyQuarter (fam D v - repeatRow (H.native v)) -
      (fam D (lQuarter v) - repeatRow (H.native (lQuarter v)))
  rw [map_sub,e,sub_sub_sub_cancel_right]

theorem local_turn (h : H.rotates) (a : correct H D i) (p : WeightTurn.PureWeight d v) :
    WeightTurn.discrepancy D v ∈ NullTwist.kernelAt tr i N := by
  rw [exact_error H h p]
  have b := (local_basis H).mp a
  exact (NullTwist.kernelAt tr i N).sub_mem
    (NullTwist.kernel_turn tr i N (b v p)) (b _ p.phase)

end NativeFlow

#print axioms NativeFlow.local_basis
#print axioms NativeFlow.exact_error
#print axioms NativeFlow.local_turn
