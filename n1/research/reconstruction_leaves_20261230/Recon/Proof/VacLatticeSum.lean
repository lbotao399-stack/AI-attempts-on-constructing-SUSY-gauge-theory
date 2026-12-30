import Recon.Stmt.Vacuum
/-! The node `LatticeSum`: only the boundary of the cube counts. -/

noncomputable section
open Function

namespace Recon.Vac
namespace Lat

theorem mem_box {n : ℕ} {k : Fin 3 → ℤ} : k ∈ box n ↔ ∀ i, -(n : ℤ) ≤ k i ∧ k i ≤ n := by simp [box, Fintype.mem_piFinset]

/-- The integers of `[-n,n]` at distance less than `b` from the ends. -/
def edge (n b : ℕ) : Finset ℤ := (Finset.Icc (-(n : ℤ)) n).filter fun z => ¬ (-(n : ℤ) + b ≤ z ∧ z + b ≤ n)

theorem card_edge (n b : ℕ) : (edge n b).card ≤ 2 * b := by
  have h : edge n b ⊆ Finset.Ioc ((n : ℤ) - b) n ∪ Finset.Ico (-(n : ℤ)) (-n + b) := by
    intro z; simp only [edge, Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ico, Finset.mem_Icc]; omega
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Ioc, Int.card_Ico]; omega

/-- The points of the cube near its boundary. -/
def rim (n b : ℕ) : Finset (Fin 3 → ℤ) := (box n).filter fun k => ¬ ∀ i, -(n : ℤ) + b ≤ k i ∧ k i + b ≤ n

theorem card_rim (n b : ℕ) : (rim n b).card ≤ 6 * b * (2 * n + 1) ^ 2 := by
  let P (i : Fin 3) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun j => if j = i then edge n b else Finset.Icc (-(n : ℤ)) n
  have h : rim n b ⊆ Finset.univ.biUnion P := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨i, hi⟩ := not_forall.1 h2
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun j => ?_⟩
    have hj := Finset.mem_Icc.2 (mem_box.1 h1 j)
    by_cases e : j = i
    · subst e; rw [if_pos rfl]; exact Finset.mem_filter.2 ⟨hj, hi⟩
    · rw [if_neg e]; exact hj
  have ci : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
  have cP (i) : (P i).card ≤ 2 * b * (2 * n + 1) ^ 2 := by
    have : (P i).card = (edge n b).card * (2 * n + 1) ^ 2 := by
      rw [Fintype.card_piFinset, Fin.prod_univ_three]
      fin_cases i <;> simp [ci] <;> ring
    rw [this]; exact Nat.mul_le_mul_right _ (card_edge n b)
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => cP i).trans ?_))
  simp; apply le_of_eq; ring

end Lat
open Lat

/-- **`LatticeSum`.** -/
theorem latticeSum : LatticeSum := by
  intro c hf h0
  let s := hf.toFinset
  let b : ℕ := s.sup fun m => Finset.univ.sup fun i => (m i).natAbs
  have hb (m) (hm : c m ≠ 0) (i) : (m i).natAbs ≤ b :=
    (Finset.le_sup (f := fun i => (m i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun m : Fin 3 → ℤ => Finset.univ.sup fun i => (m i).natAbs) (hf.mem_toFinset.2 hm))
  let D : ℝ := ∑ m ∈ s, ‖c m‖
  have D0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have all (n : ℕ) (k) : ‖∑ l ∈ box n, c (l - k)‖ ≤ D := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_image (s := box n) (g := fun l => l - k) (f := fun m => ‖c m‖) fun x _ y _ h => sub_left_injective h]
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => norm_nonneg _
    exact hf.mem_toFinset.2 (norm_ne_zero_iff.1 (Finset.mem_filter.1 hm).2)
  have inn (n : ℕ) (k : Fin 3 → ℤ) (hk : ∀ i, -(n : ℤ) + b ≤ k i ∧ k i + b ≤ n) : ∑ l ∈ box n, c (l - k) = 0 := by
    rw [← h0, ← finsum_comp_equiv (Equiv.subRight k) (f := c)]
    refine (finsum_eq_sum_of_support_subset _ fun l hl => ?_).symm
    refine Finset.mem_coe.2 ((mem_box (n := n)).2 fun i => ?_)
    have h1 := hb _ hl i
    have h2 := hk i
    simp only [Equiv.subRight_apply, Pi.sub_apply] at h1
    omega
  refine ⟨24 * b * D, fun n => ?_⟩
  have e : ∑ k ∈ box n, ∑ l ∈ box n, c (l - k) = ∑ k ∈ rim n b, ∑ l ∈ box n, c (l - k) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hn => inn n k ?_).symm
    by_contra h; exact hn (Finset.mem_filter.2 ⟨hk, h⟩)
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ D fun k _ => all n k).trans ?_)
  rw [nsmul_eq_mul]
  have h1 : ((rim n b).card : ℝ) ≤ 6 * b * (2 * n + 1) ^ 2 := by exact_mod_cast card_rim n b
  have h2 : (2 * (n : ℝ) + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ((rim n b).card : ℝ) * D ≤ 6 * b * (4 * (n + 1) ^ 2) * D := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

example : LatticeSum := latticeSum

end Recon.Vac
