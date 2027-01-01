import LatticeLinks.Faces
import LatticeLinks.Allowance

/-! Advance the plaquette bounds in one chosen direction, before the next round. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (μ : Fin 4) (U : Links X)

def Fits (b : ℝ) (m : ℕ) : Prop := ∀ x i j, flat S U x i j ≤ allowance b m i j

variable {S μ U} {b : ℝ} {m : ℕ}

theorem begin_round (h : Defect S U (b/120)) : Fits S U b 0 := by
  intro x i j
  rw [start_allowance]
  exact (defect_iff S U).mp h x i j

theorem complete_round (hb : 0 ≤ b) (h : Fits S U b 4) :
    Defect S U ((b/4)/120) := by
  rw [defect_iff]
  exact fun x i j => (h x i j).trans (end_allowance hb i j)

theorem middle (hb : 0 ≤ b) (hm : m ≤ 4) (h : Fits S U b m) : Defect S U (b/96) := by
  rw [defect_iff]
  exact fun x i j => (h x i j).trans (within hb hm i j)

theorem axis (hb : b ∈ Icc (0:ℝ) 1) (pos : μ.val = m) (h : Fits S U b m)
    (x : X) (k : Fin 3) {j : Fin 4} (hj : j ≠ μ) :
    flat (S.split μ) (links S μ U) (x,k) μ j ≤ allowance b (m+1) μ j := by
  have d := middle hb.1 (by omega) h
  apply (vertical_face S μ U hb d hj x k).trans
  apply le_trans _ (longitudinal hb.1 pos hj)
  linarith [h x μ j]

theorem advance_round (hb : b ∈ Icc (0:ℝ) 1) (pos : μ.val = m) (h : Fits S U b m) :
    Fits (S.split μ) (links S μ U) b (m+1) := by
  rintro ⟨x,k⟩ i j
  by_cases a : i = μ
  · subst i
    by_cases c : j = μ
    · subst j
      rw [flat_diag]
      unfold allowance factor
      have bp := hb.1
      split_ifs <;> positivity
    · exact axis hb pos h x k c
  by_cases c : j = μ
  · subst j
    rw [flat_swap,allowance_swap]
    exact axis hb pos h x k a
  rw [← lateral b pos a c]
  exact parallel_face S μ U hb (middle hb.1 (by omega) h) a c x k (h x i j) (h _ i j)

end LatticeLinks

#print axioms LatticeLinks.begin_round
#print axioms LatticeLinks.complete_round
#print axioms LatticeLinks.middle
#print axioms LatticeLinks.axis
#print axioms LatticeLinks.advance_round
