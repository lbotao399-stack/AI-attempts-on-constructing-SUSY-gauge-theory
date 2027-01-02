import AxialSupply.Square

/-! Telescope between two arbitrary positions, counting every interior link at most once. The terminal position does not need a difference estimate. -/
namespace XuGap.AxialSupply
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}

variable (f c : Fin p → ℝ) (hc : ∀ t, 0 ≤ c t)
    (hd : ∀ t : Fin p, t.val+1 < p → |f (increase t) - f t| ≤ c t)

include hc hd in
theorem segment (u v : Fin p) (h : u.val ≤ v.val) : |f v - f u| ≤ ∑ t, c t := by
  let point : ℕ → Fin p := fun k => if h : k < p then ⟨k,h⟩ else u
  have hit (t : Fin p) : point t.val = t := by simp [point]
  have place {k : ℕ} (hk : k < p) : (point k).val = k := by simp [point,hk]
  rw [← hit v,← hit u,← Finset.sum_Ico_sub (fun k => f (point k)) h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let I := Finset.Ico u.val v.val
  calc
    _ ≤ ∑ k ∈ I, c (point k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkv := (Finset.mem_Ico.mp hk).2
      have e : (point k).val + 1 < p := by rw [place (by omega)]; omega
      have inc : increase (point k) = point (k+1) := by
        apply Fin.ext
        rw [increase,dif_pos e]
        simp only [place (show k < p by omega),place (show k+1 < p by omega)]
      rw [← inc]
      exact hd _ e
    _ = ∑ t ∈ I.image point, c t := by
      symm
      apply Finset.sum_image
      intro i hi j hj he
      have a := (Finset.mem_Ico.mp hi).2
      have b := (Finset.mem_Ico.mp hj).2
      exact (place (k:=i) (by omega)).symm.trans
        ((congrArg Fin.val he).trans (place (by omega)))
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg hc

include hc hd in
theorem line (u v : Fin p) : f u ≤ f v + ∑ t, c t := by
  have e : |f u - f v| ≤ ∑ t, c t := by
    rcases le_total u.val v.val with h|h
    · rw [abs_sub_comm]
      exact segment f c hc hd u v h
    exact segment f c hc hd v u h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) e)

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.segment
#print axioms XuGap.AxialSupply.line
