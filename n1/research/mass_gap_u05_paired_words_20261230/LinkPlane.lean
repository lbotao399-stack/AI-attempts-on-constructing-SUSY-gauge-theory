import PairedWords.CenteredChart
import PairedWords.Strict

/-! Exact conjugation of the reflection by a profile translation. The two supports keep their margins. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {k : ℕ}
open LatticeMove
open TwistedVacuum
variable (tr : Trajectory) (i N : ℕ) (μ : Fin 4)

def shiftList (v : E4) (w : Word) := w.map (shiftM v)

def across {tr : Trajectory} (D : Notes tr) (μ : Fin 4) (v : E4) (w : Word) :=
  shiftList v (reflW D.θ μ (shiftList (-v) w))

theorem undo_shift (v : E4) (w : Word) : shiftList (-v) (shiftList v w) = w := by
  have e : (shiftM (-v)) ∘ shiftM v = id := by
    funext p
    refine Prod.ext ?_ ?_
    · rfl
    ext x
    change p.2 (x - -v - v) = p.2 x
    rw [sub_neg_eq_add,add_sub_cancel_right]
  rw [shiftList,shiftList,List.map_map,e,List.map_id]

theorem conjugate_shift (D : Notes tr) (v : E4) (p q : Word) :
    across D μ v (shiftList v p) ++ shiftList v q = shiftList v (doubled D μ p q) := by
  rw [across,undo_shift,doubled,shiftList,shiftList,shiftList,List.map_append]

theorem across_eval (D : Notes tr) (v : E4) (p : Mark) (x : E4) :
    (shiftM v (reflM D.θ μ (shiftM (-v) p))).2 x =
      star (p.2 (LatticeDag.BoundsSplit.flip μ (x-v) + v)) := by
  change star (p.2 (LatticeDag.BoundsSplit.flip μ (x-v) - -v)) = _
  rw [sub_neg_eq_add]

theorem shifted_strict {A : Set Label} {w : Word} {δ : ℝ} (hw : Strict tr i μ δ A w)
    (v : E4) (p : Mark) (hp : p ∈ shiftList v w) (x : E4) (hx : x ∈ tsupport p.2) :
    δ + v μ ≤ x μ ∧ x μ ≤ v μ + tr.side i / 2 - δ := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have h1 := hw.2.2.1 r hr _ (shiftT_supp hx)
  have h2 := (le_abs_self _).trans (hw.2.1 r hr _ (shiftT_supp hx) μ)
  change δ ≤ x μ - v μ at h1
  change x μ - v μ ≤ _ at h2
  constructor <;> linarith

#print axioms PairedWords.shiftList
#print axioms PairedWords.across
#print axioms PairedWords.undo_shift
#print axioms PairedWords.conjugate_shift
#print axioms PairedWords.across_eval
#print axioms PairedWords.shifted_strict

end PairedWords
end
