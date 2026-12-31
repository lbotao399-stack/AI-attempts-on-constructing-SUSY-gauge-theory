import PairedWords.Shifts
import PairedWords.TranslateFamily

/-! No wrap occurs at a site when its translated physical coordinate is inside the open torus chart. -/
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

theorem site_add (d : Fin 4 → ℤ) (x : Site (tr.size i N))
    (h : ∀ ν, |(tr.pos i N x + latticeVec tr N d) ν| < tr.side i / 2) :
    tr.pos i N (shiftSite d x) = tr.pos i N x + latticeVec tr N d := by
  have hb (ν : Fin 4) :
      0 ≤ ((coord x ν).val : ℤ) + d ν ∧ ((coord x ν).val : ℤ) + d ν < tr.size i N := by
    have e : (tr.pos i N x + latticeVec tr N d) (ν+1) =
        tr.a N * ((((coord x ν).val : ℤ) + d ν : ℤ) - (tr.size i N : ℝ)/2) := by
      change tr.pos i N x (ν+1) + latticeVec tr N d (ν+1) = _
      rw [pos_apply,vec_apply,add_sub_cancel_right]
      push_cast
      ring
    apply coord_in
    rw [← e]
    exact h _
  have hc := (translate_inner hb).2
  ext ν
  change tr.pos i N (shiftSite d x) ν = tr.pos i N x ν + latticeVec tr N d ν
  have e : ((coord (shiftSite d x) (ν-1)).val : ℝ) =
      (coord x (ν-1)).val + (d (ν-1) : ℝ) := by exact_mod_cast hc (ν-1)
  rw [pos_apply,pos_apply,vec_apply,e]
  ring

theorem vec_neg (tr : Trajectory) (N : ℕ) (d : Fin 4 → ℤ) :
    latticeVec tr N (-d) = -latticeVec tr N d := by
  ext ν
  change latticeVec tr N (-d) ν = -latticeVec tr N d ν
  simp [vec_apply]

theorem support_forward {x : E4} (h : x ∈ tsupport f) (v : E4) :
    x + v ∈ tsupport (shiftT v f) := by
  have e : shiftT (-v) (shiftT v f) = f := by
    simpa only [neg_neg,slide_eq] using slide_inv (-v) f
  have ht : x ∈ tsupport (shiftT (-v) (shiftT v f)) := by rwa [e]
  simpa only [sub_neg_eq_add] using shiftT_supp ht

#print axioms PairedWords.site_add
#print axioms PairedWords.vec_neg
#print axioms PairedWords.support_forward

end PairedWords
end
