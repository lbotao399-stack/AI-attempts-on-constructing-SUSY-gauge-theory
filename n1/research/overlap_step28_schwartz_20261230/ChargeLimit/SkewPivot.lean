import Paper.Pfaffian

/-! Eliminate two rows and columns of a complex alternating matrix.
No inverse of the full matrix is involved. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Skew
variable {n ι : Type}

def wedge (u v : n → ℂ) : Matrix n n ℂ := Matrix.of fun i j => u i * v j - v i * u j

lemma wedge_alt (u v : n → ℂ) (i j : n) : wedge u v i j = -wedge u v j i := by
  simp only [wedge,Matrix.of_apply]
  ring

lemma zero_diag {A : Matrix n n ℂ} (ha : ∀ i j, A i j = -A j i) (i : n) :
    A i i = 0 := by
  linear_combination (1/2:ℂ) * (ha i i)

theorem peel [DecidableEq n] {S : Finset n} {A : Matrix n n ℂ}
    (ha : ∀ i j, A i j = -A j i) (hs : ∀ i ∉ S, ∀ j, A i j = 0)
    {p q : n} (h : A p q ≠ 0) :
    ∃ (T : Finset n) (u v : n → ℂ), T.card + 2 = S.card ∧
      ∀ i ∉ T, ∀ j, (A - wedge u v) i j = 0 := by
  have hp : p ∈ S := by_contra fun e => h (hs p e q)
  have hq : q ∈ S := by_contra fun e => h (by rw [ha,hs q e,neg_zero])
  have hn : q ≠ p := by rintro rfl; exact h (zero_diag ha _)
  let u (i : n) := A i q / A p q
  let v (i : n) := A p i
  refine ⟨(S.erase p).erase q,u,v,?_,?_⟩
  · have hq' := Finset.mem_erase.mpr ⟨hn,hq⟩
    rw [show 2 = 1+1 from rfl,← Nat.add_assoc,Finset.card_erase_add_one hq',
      Finset.card_erase_add_one hp]
  intro i hi j
  simp only [Matrix.sub_apply,wedge,Matrix.of_apply,u,v]
  by_cases e : i = p
  · rw [e,div_self h,zero_diag ha,one_mul,zero_mul,sub_zero,sub_self]
  by_cases d : i = q
  · rw [d,zero_diag ha,zero_div,zero_mul,mul_div_cancel₀ _ h,ha q j]
    ring
  have he : i ∉ S := fun k => hi (Finset.mem_erase.mpr ⟨d,Finset.mem_erase.mpr ⟨e,k⟩⟩)
  rw [hs i he,hs i he,ha p i,hs i he]
  simp

end ChargeLimit.Skew
