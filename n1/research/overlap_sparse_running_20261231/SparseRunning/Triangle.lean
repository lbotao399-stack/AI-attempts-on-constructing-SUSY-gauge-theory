import SparseRunning.Powers

/-! Only unordered pairs of powers are needed for the generator. The space acts on every table, including nonsymmetric ones. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

abbrev Tri (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

def triangle (d : ℕ) := Fintype.card (Tri d)

theorem triangle_le {d : ℕ} (h : d ≤ 6) : triangle d ≤ 21 := by
  interval_cases d <;> decide

variable {d : ℕ} (m : Fin d → Fin d → ℂ)

def pairOp (a b : ℕ) :=
  left m ^ a * right m ^ b + left m ^ b * right m ^ a

def member (ij : Tri d) := pairOp m ij.val.1.val ij.val.2.val

def space := Submodule.span ℂ (Set.range (member m))

theorem rank_space : Module.finrank ℂ (space m) ≤ triangle d :=
  finrank_range_le_card (member m)

theorem exchange (a b : ℕ) : pairOp m a b = pairOp m b a := add_comm _ _

theorem inside {a b : ℕ} (ha : a < d) (hb : b < d) :
    pairOp m a b ∈ space m := by
  rcases le_total a b with p|p
  · exact Submodule.subset_span ⟨⟨(⟨a,ha⟩,⟨b,hb⟩),p⟩,rfl⟩
  · rw [exchange]
    exact Submodule.subset_span ⟨⟨(⟨b,hb⟩,⟨a,ha⟩),p⟩,rfl⟩

theorem cancel_pair {A : Type*} [Ring A] [Algebra ℂ A] (L R : A) (c : ℕ → ℂ)
    (l : (∑ k ∈ Finset.range d, c k • L ^ k) + L ^ d = 0)
    (r : (∑ k ∈ Finset.range d, c k • R ^ k) + R ^ d = 0) (b : ℕ) :
    ∑ k ∈ Finset.range d, c k • (L ^ k * R ^ b + L ^ b * R ^ k) =
      - (L ^ d * R ^ b + L ^ b * R ^ d) := by
  have z := congrArg (fun a => a * R ^ b) (add_eq_zero_iff_eq_neg.mp l)
  have y := congrArg (fun a => L ^ b * a) (add_eq_zero_iff_eq_neg.mp r)
  simp only [Finset.sum_mul, smul_mul_assoc, neg_mul] at z
  simp only [Finset.mul_sum, mul_smul_comm, mul_neg] at y
  simp only [smul_add, Finset.sum_add_distrib, z, y, neg_add]

set_option synthInstance.maxHeartbeats 100000 in
theorem boundary (b : ℕ) (h : ∀ k < d, pairOp m k b ∈ space m) :
    pairOp m d b ∈ space m := by
  obtain ⟨c,l,r⟩ := common_poly m
  have p : ∑ k ∈ Finset.range d, c k • pairOp m k b = - pairOp m d b :=
    cancel_pair (left m) (right m) c l r b
  rw [← Submodule.neg_mem_iff, ← p]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (h k (Finset.mem_range.1 hk))

end SparseRunning

#print axioms SparseRunning.triangle_le
#print axioms SparseRunning.rank_space
#print axioms SparseRunning.exchange
#print axioms SparseRunning.inside
#print axioms SparseRunning.cancel_pair
#print axioms SparseRunning.boundary
