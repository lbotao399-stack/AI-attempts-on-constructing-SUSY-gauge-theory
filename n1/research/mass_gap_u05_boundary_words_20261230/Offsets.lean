import BoundaryWords.WordRule

/-! Bookkeeping for finite differences. A sampled field has a label, its original test, a half-step offset and a difference order. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}

structure ShiftedMark where
  base : Mark
  offset : ℕ
  degree : ℕ

abbrev SeriesWord := List ShiftedMark

def original (w : Word) : SeriesWord := w.map fun p => ⟨p,0,0⟩

def advanceMark (a : ShiftedMark) : ShiftedMark := {a with offset := a.offset+1}

def differ (a : ShiftedMark) : ShiftedMark := {a with degree := a.degree+1}

def sampled (v : E4) (j : ℕ) (a : ShiftedMark) : Mark :=
  (a.base.1, shiftT ((j+a.offset) • v) (diffTest v a.base.2 a.degree))

def shifted (v : E4) (j : ℕ) (l : SeriesWord) : Word := l.map (sampled v j)

theorem shifted_original (v : E4) (j : ℕ) (w : Word) :
    shifted v j (original w) = shiftList (j • v) w := by
  simp only [original,shifted,List.map_map,shiftList]
  rfl

theorem sampled_step (v : E4) (j : ℕ) (a : ShiftedMark) :
    sampled v j (advanceMark a) = sampled v (j+1) a := by
  simp only [sampled,advanceMark]
  rw [show j + (a.offset + 1) = j + 1 + a.offset by omega]

theorem sample_sub (v : E4) (j : ℕ) (a : ShiftedMark) :
    sampled v j (differ a) =
      (a.base.1,(sampled v (j+1) a).2 - (sampled v j a).2) := by
  refine Prod.ext ?_ ?_
  · rfl
  ext x
  simp only [sampled,differ,diffTest,SchwartzMap.sub_apply]
  change diffTest v a.base.2 a.degree (x - (j+a.offset) • v - v) -
    diffTest v a.base.2 a.degree (x - (j+a.offset) • v) =
    diffTest v a.base.2 a.degree (x - (j+1+a.offset) • v) - _
  rw [sub_sub,← succ_nsmul,show j+1+a.offset = j+a.offset+1 by omega]
  rfl

#print axioms BoundaryWords.ShiftedMark
#print axioms BoundaryWords.SeriesWord
#print axioms BoundaryWords.original
#print axioms BoundaryWords.advanceMark
#print axioms BoundaryWords.differ
#print axioms BoundaryWords.sampled
#print axioms BoundaryWords.shifted
#print axioms BoundaryWords.shifted_original
#print axioms BoundaryWords.sampled_step
#print axioms BoundaryWords.sample_sub

end BoundaryWords
end
