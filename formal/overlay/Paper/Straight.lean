import Paper.Center

/-! # Counting straight segments on a centered gauge cell

The correction of the prescribed gauge average is controlled in a sum
over bonds. The assumption on each bond comes from the differentiated
constraint. Tree velocities vanish, including on any tree edges among
the three straight positions. -/

namespace Paper.Center
open Finset
noncomputable section
variable {N : ℕ+}

/-- Translating all centered cells by a fixed vector still partitions the lattice.
A centered gauge cell starts about 3y, one lower in every axis than the matter cell. -/
theorem translated_cells (t : Lattice (N*3)) (f : Lattice (N*3) → ℝ) :
    ∑ y : Lattice N, ∑ d, f (cellSite y d - (fun _ => 1) + t) = ∑ x, f x := by
  rw [← Center.sum (fun x => f (x - (fun _ => 1) + t))]
  exact Equiv.sum_comp ((Equiv.subRight (fun _ => 1)).trans (Equiv.addRight t)) f

/-- Each directed edge occurs three times in the straight parts.
The average of the squared sums of speed norms costs at most one ninth. -/
theorem straight (i : Fin 4) (a : Lattice (N*3) → ℝ) :
    ∑ y : Lattice N, ∑ d : Fin 4 → Fin 3,
      (∑ r : Fin 3, a (cellSite y d - (fun _ => 1) + r.val • unitStep i))^2 ≤
      9 * ∑ x, a x ^ 2 := by
  let f := fun y d (r : Fin 3) => a (cellSite y d - (fun _ => 1) + r.val • unitStep i)
  have h : ∀ y d, (∑ r, f y d r)^2 ≤ 3 * ∑ r, f y d r ^ 2 := by
    intro y d
    simpa using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=f y d)
  refine le_trans (sum_le_sum (fun y _ => sum_le_sum (fun d _ => h y d))) ?_
  simp only [← mul_sum]
  rw [show (∑ y, ∑ d, ∑ r, f y d r ^ 2) = 3 * ∑ x, a x ^ 2 from ?_]
  · exact le_of_eq (by ring)
  simp_rw [sum_comm (s:=univ (α:=Fin 4 → Fin 3)) (t:=univ (α:=Fin 3))]
  rw [sum_comm]
  have e (r : Fin 3) : (∑ y, ∑ d, f y d r ^ 2)=∑ x, a x ^ 2 :=
    translated_cells (r.val • unitStep i) (fun x => a x ^ 2)
  simp [e]

theorem correction (i : Fin 4) (a : Lattice (N*3) → ℝ)
    (b : Lattice N → ℝ)
    (h : ∀ y, |b y| ≤ 4/81 * ∑ d : Fin 4 → Fin 3,
      (∑ r : Fin 3, a (cellSite y d - (fun _ => 1) + r.val • unitStep i))^2) :
    (∑ y, |b y|) ≤ 4/9 * ∑ x, a x ^ 2 := by
  have p := sum_le_sum (s:=univ) (fun y _ => h y)
  rw [← mul_sum] at p
  linarith only [p, straight i a]

theorem spectrum {δ A D B K : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ δ) (cap : δ ≤ 1/2^30)
    (lo : A ≤ 512^2 * D) (hi : D ≤ 24*A) (corr : B ≤ 4/9*A)
    (err : |K-D| ≤ δ*(24*A+6*27*B)) :
    |K-D| ≤ 96*δ*A ∧ 1/2^19*A ≤ K ∧ K ≤ 25*A := by
  have e := err.trans (show δ*(24*A+6*27*B) ≤ 96*δ*A by
    nlinarith only [mul_le_mul_of_nonneg_left corr hd])
  obtain ⟨l,u⟩ := abs_le.mp e
  exact ⟨e,by nlinarith [mul_le_mul_of_nonneg_right cap ha],
    by nlinarith [mul_le_mul_of_nonneg_right cap ha]⟩

end
end Paper.Center
