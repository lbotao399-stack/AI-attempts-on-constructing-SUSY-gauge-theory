import ExactContacts.WordDegree
import LatticeMove.Shift

/-!
# Fixed-radius link neighbourhoods, including wrapping paths
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def sides (x : Fin n) (m : ℕ) : Finset (Fin n) :=
  (Finset.Icc (-(m:ℤ)) m).image fun i => x + i • (1:Fin n)

def region (x : Site n) (m : ℕ) :=
  (sides x.1 m ×ˢ sides x.2.1 m ×ˢ sides x.2.2.1 m ×ˢ sides x.2.2.2 m) ×ˢ
    (Finset.univ : Finset (Fin 4))

def capacity (m : ℕ) := (2*m+1)^4 * 4

theorem sides_card (x : Fin n) (m : ℕ) : (sides x m).card ≤ 2*m+1 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]; omega

theorem region_card (x : Site n) (m : ℕ) : (region x m).card ≤ capacity m := by
  simp only [region,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  refine (Nat.mul_le_mul_right 4 (Nat.mul_le_mul (sides_card x.1 m)
    (Nat.mul_le_mul (sides_card x.2.1 m)
      (Nat.mul_le_mul (sides_card x.2.2.1 m) (sides_card x.2.2.2 m))))).trans_eq ?_
  unfold capacity
  ring

def Near (m : ℕ) (x y : Site n) :=
  ∀ i, ∃ z : ℤ, -(m:ℤ) ≤ z ∧ z ≤ m ∧ coord y i = coord x i + z • (1:Fin n)

variable {x y : Site n} {m : ℕ}

theorem Near.same (x : Site n) : Near 0 x x :=
  fun _ => ⟨0,by simp,by simp,by simp⟩

theorem Near.at_link (h : Near m x y) (p : m ≤ k) (μ : Fin 4) : (y,μ) ∈ region x k := by
  have a (i) : coord y i ∈ sides (coord x i) k := by
    obtain ⟨z,b,c,d⟩ := h i
    exact Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,d.symm⟩
  simp only [region,Finset.mem_product,Finset.mem_univ,and_true]
  exact ⟨a 0,a 1,a 2,a 3⟩

theorem Near.next (h : Near m x y) (μ : Fin 4) : Near (m+1) x (advance y μ) := by
  intro i
  obtain ⟨z,b,c,d⟩ := h i
  rw [LatticeMove.coord_advance,d]
  split
  · exact ⟨z+1,by omega,by omega,by simp [add_smul,add_assoc]⟩
  exact ⟨z,by omega,by omega,rfl⟩

theorem Near.previous (h : Near m x y) (μ : Fin 4) : Near (m+1) x (retreat y μ) := by
  intro i
  obtain ⟨z,b,c,d⟩ := h i
  have e := LatticeMove.coord_advance (retreat y μ) μ i
  rw [LatticeMove.advance_retreat,d] at e
  split at e
  · refine ⟨z-1,by omega,by omega,?_⟩
    rw [sub_smul,one_smul,←add_sub_assoc,e,add_sub_cancel_right]
  exact ⟨z,by omega,by omega,e.symm⟩

end ExactContacts.Fluctuation
