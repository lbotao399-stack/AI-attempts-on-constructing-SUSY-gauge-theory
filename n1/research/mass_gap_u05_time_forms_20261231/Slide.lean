import MassBridge.Result

/-! One odd insertion crosses the time seam. The law holds before gauge averaging. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {n : ℕ} [NeZero n]

theorem slide_slot (M : Op n) (j : Slot n) (X : Obs n) :
    berezinOf M (X * (-FreeAlgebra.ι ℂ j)) = berezinOf M (FreeAlgebra.ι ℂ j * X) := by
  induction mem_mon X using Submodule.span_induction with
  | zero => simp
  | add a b _ _ h g => simp only [add_mul, mul_add, map_add, h, g]
  | smul c a _ h => rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,h]
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    have ha : mon a ∈ Par n a.length := Submodule.subset_span ⟨a,rfl,rfl⟩
    have hj := Par.slot j
    have h : (a.length : ZMod 2) = 0 ∨ (a.length : ZMod 2) = 1 := by
      exact (show ∀ p : ZMod 2, p = 0 ∨ p = 1 from by decide) _
    rcases h with h|h
    · rw [h] at ha
      rw [mul_neg,map_neg,berezinOf_odd M (by simpa using Par.mul ha hj),
        berezinOf_odd M (by simpa using Par.mul hj ha),neg_zero]
    · rw [h] at ha
      have hh := odd_comm ha hj M 1 1
      simp only [one_mul,mul_one,map_sub,neg_smul,one_smul,map_neg] at hh
      rw [mul_neg,map_neg]
      exact neg_eq_iff_add_eq_zero.mpr (by simpa [sub_eq_add_neg,add_comm] using hh)

#print axioms TimeForms.slide_slot

end TimeForms
end
