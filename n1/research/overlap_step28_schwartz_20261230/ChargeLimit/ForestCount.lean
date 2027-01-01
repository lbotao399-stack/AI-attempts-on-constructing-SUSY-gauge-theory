import ChargeLimit.ForestOrder

/-! Exact overlap counts for the 16 corners. The argument uses only bit flips. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

def hit (b : Bit) (i : Fin 4) := if b i then (1:ℝ) else 0

lemma hit_nonneg (b : Bit) (i : Fin 4) : 0 ≤ hit b i := by
  unfold hit
  split <;> norm_num

lemma hit_flip (b : Bit) (i : Fin 4) :
    hit (Whitney.flip i b) i = 1 - hit b i := by
  cases h : b i <;> simp [Whitney.flip,hit,h]

lemma hit_other (b : Bit) (h : k ≠ i) :
    hit (Whitney.flip i b) k = hit b k := by simp [Whitney.flip,hit,h]

theorem eight (i : Fin 4) : ∑ b, hit b i = 8 := by
  have h := Equiv.sum_comp (Whitney.flip i) (fun b => hit b i)
  simp only [hit_flip,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Whitney.sixteen,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

theorem intersection (i j : Fin 4) :
    ∑ b, hit b i * hit b j = 4 + if i = j then 4 else 0 := by
  by_cases he : i = j
  · have h (b : Bit) : hit b i * hit b i = hit b i := by
      unfold hit
      split <;> norm_num
    rw [← he]
    simp only [h,eight]
    norm_num
  have h := Equiv.sum_comp (Whitney.flip i) (fun b => hit b i * hit b j)
  simp only [hit_flip,hit_other _ (Ne.symm he),sub_mul,one_mul,Finset.sum_sub_distrib,eight] at h
  rw [if_neg he]
  linarith

lemma size_eq (b : Bit) (i : Fin 4) :
    ((active (lo b i)).card:ℝ) = ∑ k ∈ Finset.univ.erase i, hit b k := by
  rw [active_lo]
  have h : (active b).erase i = (Finset.univ.erase i).filter (fun k => b k = true) := by
    ext k
    simp
  rw [h]
  simp [hit]

theorem sixteen (i j : Fin 4) :
    ∑ b, ((active (lo b i)).card:ℝ) * hit b j ≤ 16 := by
  simp only [size_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [intersection,Finset.sum_add_distrib]
  by_cases he : j = i <;> norm_num [he]

end ChargeLimit.Forest
