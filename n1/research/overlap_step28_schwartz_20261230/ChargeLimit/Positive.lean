import ChargeLimit.Grid
import ChargeLimit.Gram
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A constant bulk row of a positive Gram matrix cannot be negative.
The error is the actual number of cells in a collar times a fixed bound. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit.Grid

def embed (d : ℕ) : Index ↪ Index where
  toFun i k := i k + d
  inj' := by
    intro i j h
    ext k
    exact Nat.add_right_cancel (congrFun h k)

lemma embedded {n d : ℕ} : (box n).map (embed d) ⊆ box (n+d) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_range.mpr ?_
  change i k + d < _
  have he : i k < 2*n+1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hi k)
  omega

lemma center_embed (n d : ℕ) (i : Index) : center (n+d) (embed d i) = center n i := by
  ext k
  change ((i k + d:ℕ):ℝ) - ((n + d:ℕ):ℝ) = _
  simp [center]

private lemma cubic {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 - x^3 ≤ (3*y + 3*y^2 + y^3)*x^2 := by
  have h : x ≤ x^2 := by nlinarith
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg y)
  have h'' := mul_le_mul_of_nonneg_left (hx.trans h) (pow_nonneg hy 3)
  nlinarith

private lemma coefficient {r B : ℝ} (hB : 0 ≤ B) (d : ℕ)
    (h : ∀ n : ℕ, 0 ≤ (2*(n:ℝ)+1)^3*r +
      ((2*((n:ℝ)+d)+1)^3 - (2*(n:ℝ)+1)^3)*B) : 0 ≤ r := by
  by_contra! hr
  let y : ℝ := 2*d
  let A := 3*y + 3*y^2 + y^3
  obtain ⟨n,hn⟩ := exists_nat_gt (A*B/(-r))
  let x : ℝ := 2*n+1
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hy : 0 ≤ y := by unfold y; positivity
  have hneg : x*r + A*B < 0 := by
    have h' : A*B/(-r) < x :=
      hn.trans (by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith [(div_lt_iff₀ (neg_pos.mpr hr)).mp h']
  have he : 0 ≤ x^3*r + ((x+y)^3 - x^3)*B := by
    rw [show x+y = 2*((n:ℝ)+d)+1 by unfold x y; ring]
    exact h n
  have hh : 0 ≤ x^2*(x*r + A*B) := by
    calc
      _ ≤ _ := he
      _ ≤ x^3*r + (A*x^2)*B := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (cubic hx hy) hB)
      _ = _ := by ring
  exact hh.not_gt (mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans_le hx) _) hneg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bulk_nonneg (v : Spatial → E) {r M : ℝ} {L : ℝ} (hM : 0 ≤ M)
    (hb : ∀ c, ‖v c‖ ≤ M) (q : ℕ)
    (hd : ∀ c e, (q:ℝ) < ‖c-e‖ → ⟪v c,v e⟫_ℝ = 0)
    (hbulk : ∀ N : ℕ, ∀ c : Spatial, ‖c‖ + L ≤ (N:ℝ) - 1 →
      ⟪v c, ∑ j ∈ box N, v (center N j)⟫_ℝ = r) : 0 ≤ r := by
  obtain ⟨d,hδ⟩ := exists_nat_ge (L+1)
  let B := ((offsets q).card:ℝ) * M^2
  apply coefficient (B:=B) (by unfold B; positivity) d
  intro n
  let N := n+d
  let J := (box n).map (embed d)
  let s := box N
  let z (i : Index) := v (center N i)
  let f (i : Index) := ⟪z i, ∑ j ∈ s, z j⟫_ℝ
  have hsub : J ⊆ s := embedded
  have h0 : 0 ≤ ∑ i ∈ s, f i := by
    unfold f
    rw [← sum_inner]
    exact real_inner_self_nonneg
  have hi (i : Index) (h : i ∈ J) : f i = r := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    apply hbulk
    rw [show N = n + d from rfl,center_embed,Nat.cast_add]
    linarith [center_le hj]
  have ho (i : Index) (h : i ∈ s) : f i ≤ B := by
    unfold f
    rw [inner_sum]
    apply Gram.sparse_row (s:=s) (N:=Near q N) (f:=fun i j => ⟪z i,z j⟫_ℝ)
      (neighbours q N) (sq_nonneg M) _ _ i h
    · exact fun i _ j _ hnot => hd _ _ (lt_of_not_ge hnot)
    · intro i _ j _ _
      rw [sq]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hb _) (hb _) (norm_nonneg _) hM))
  have h1 : ∑ i ∈ s, f i ≤ ∑ _i ∈ J, r + ∑ _i ∈ s \ J, B := by
    rw [← Finset.sum_sdiff hsub,add_comm]
    exact add_le_add (Finset.sum_le_sum fun i h => (hi _ h).le)
      (Finset.sum_le_sum fun i h => ho _ (Finset.mem_sdiff.mp h).1)
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub)] at h1
  have h2 := h0.trans h1
  simpa only [J,Finset.card_map,s,N,box_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat] using h2

end ChargeLimit.Grid
