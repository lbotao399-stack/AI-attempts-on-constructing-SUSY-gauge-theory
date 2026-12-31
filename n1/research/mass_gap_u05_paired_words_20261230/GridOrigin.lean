import PairedWords.Shifts
import PairedWords.LinkPlane

/-! If a cell has 2r+1 sites on a side, the grid plane at minus half a cell differs from the chosen link plane by r whole steps. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ} [NeZero n]

def anchor (μ : Fin 4) (r : ℕ) (ν : Fin 4) : ℤ :=
  if μ-1 = ν then -(r : ℤ) else 0

theorem plane_spacing {r : ℕ} (h : D.a₀ = ((2*r+1 : ℕ) : ℝ) * tr.a N) (μ : Fin 4) :
    normal μ (-D.a₀/2) = delta tr μ N + latticeVec tr N (anchor μ r) := by
  ext ν
  change normal μ _ ν = delta tr μ N ν + latticeVec tr N _ ν
  rw [delta,normal_apply,normal_apply,vec_apply,anchor,h]
  simp only [sub_left_inj]
  by_cases e : μ = ν
  · subst ν
    simp only [if_true]
    push_cast
    ring
  · simp [e]

def gridFlip (μ : Fin 4) (r : ℕ) (x : Site n) :=
  shiftSite (anchor μ r) (reflect (μ-1) (shiftSite (-anchor μ r) x))

theorem rev_formula (j : Fin n) : j.rev = -1 - j := by
  have he : j.rev.val + 1 + j.val = n := by
    rw [Fin.val_rev]
    omega
  have hc := congrArg (fun a : ℕ => (a : Fin n)) he
  simp only [Nat.cast_add,Nat.cast_one,cast_value,Fin.natCast_self] at hc
  rw [eq_sub_iff_add_eq,eq_neg_iff_add_eq_zero]
  simpa only [add_right_comm] using hc

theorem gridFlip_coord (μ : Fin 4) (r : ℕ) (x : Site n) (ν : Fin 4) :
    coord (gridFlip μ r x) ν =
      if μ-1 = ν then -(((2*r+1 : ℕ) : Fin n)) - coord x ν else coord x ν := by
  simp only [gridFlip,coord_shift,coord_reflect,class_cast,Pi.neg_apply,Int.cast_neg]
  by_cases h : μ-1 = ν
  · simp only [if_pos h,rev_formula,anchor]
    push_cast
    ring
  · simp [h,anchor]

theorem gridFlip_shift (μ : Fin 4) (r : ℕ) (x : Site n) :
    gridFlip μ r (shiftSite (anchor μ r) x) = shiftSite (anchor μ r) (reflect (μ-1) x) := by
  rw [gridFlip,shifts_comp,add_neg_cancel,shifts_zero]

#print axioms PairedWords.anchor
#print axioms PairedWords.plane_spacing
#print axioms PairedWords.gridFlip
#print axioms PairedWords.rev_formula
#print axioms PairedWords.gridFlip_coord
#print axioms PairedWords.gridFlip_shift

end PairedWords
end
