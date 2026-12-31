import TargetReconstruction.Periodic.ChainMixed
import TargetReconstruction.Periodic.ChainLinks

/-! # Uniform exponential growth of chains -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

/-- A zero test makes every nonempty chain vanish. -/
theorem zero_chain (s : ValueLaws o G) {u w : Word V} (v : V) (e X : ℝ) (hX : 0 ≤ X)
    (ord : ∀ k : ℕ, Decreasing (u ++ chain o e v 0 k ++ back (2 * k * e) w)) :
    Grows X fun k => value G (u ++ chain o e v 0 k ++ back (2 * k * e) w) := by
  refine ⟨‖value G (u ++ chain o e v 0 0 ++ back (2 * (0 : ℕ) * e) w)‖, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    have hz : link o e v 0 0 = (o.star v, 0) := by
      rw [link, if_pos (by simp)]
      refine Prod.ext rfl (SchwartzMap.ext fun x => ?_)
      simp [shift_apply, mirrorT_apply]
    have h := ord (k+1)
    simp only [chain, List.range_succ_eq_map, List.map_cons, hz, List.append_assoc,
      List.cons_append] at h ⊢
    rw [val_zero_test s h, norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hX _)

set_option maxHeartbeats 1000000 in
/-- Bound the chain when every outer test is supported near a point. -/
theorem chain_small {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ValueLaws o G) (C : Constants V)
    (cells : ∀ κ c w, Decreasing w → InCells ℓ κ c w → ‖value G w‖ ≤ C.factors κ c w)
    {m : ℕ} {e : ℝ} (hm : 0 < m) (side : ℓ = 2 * m * e) (he : 0 < e) (he1 : e ≤ 1)
    {v : V} {A : Finset V} (hv : v ∈ A) (hs : o.star v ∈ A)
    {g : Test} {b : Space} (hc : HasCompactSupport g) (hne : g ≠ 0) (hb : b 3 = 0)
    (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4)
    {u w : Word V} (huw : Decreasing (u ++ w)) (hu : Above u) (hw : Below w)
    {q : ℕ} (len : (u ++ w).length = q) {ρ : ℝ} (hρ : 0 < ρ)
    (hρe : ρ * (8 * ((q : ℝ) + 1)) = e) (small : ∀ p ∈ u ++ w, Near ρ p) :
    Grows (factor C ⟨A, e / 4⟩ * size (C.r A) g)
      fun k => value G (u ++ chain o e v g k ++ back (2 * k * e) w) := by
  classical
  obtain ⟨δ, hδ, gap⟩ := exists_gap huw
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hside : 2 * e ≤ ℓ := by rw [side]; nlinarith
  have hq : (q + 1) * (4 * ρ) ≤ ℓ := by linarith
  have h4 : ρ ≤ e / 4 := by nlinarith
  have hε : 0 < min ρ δ := lt_min hρ hδ
  have ε4 := (min_le_left ρ δ).trans h4
  let κ₁ : Kind V := ⟨A,e / 4⟩
  let κ₂ : Kind V := ⟨((u ++ w).map Prod.fst).toFinset ∪ A, min ρ δ⟩
  let κ : Bool → Kind V := fun t => cond t κ₂ κ₁
  have ep : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1 := by
    rintro (_|_)
    · change 0 < e / 4 ∧ e / 4 ≤ 1
      constructor <;> linarith
    · exact ⟨hε, ε4.trans (by linarith)⟩
  obtain ⟨B,_,hB⟩ := exists_size (C.r κ₂.labels) ((v,g) :: (u ++ w))
  let X := factor C κ₁ * size (C.r A) g
  refine ⟨X ^ q * max 1 (factor C κ₂ * B / X) ^ (q + q * m), fun k => ?_⟩
  let t : ℝ := 2 * k * e
  obtain ⟨y, hy, place'⟩ := place len hℓ hρ (min_le_left ρ δ) hq small t (base ℓ e b)
  have hy' : ∀ μ, base ℓ e b μ ≤ y μ ∧ y μ ≤ base ℓ e b μ + e / 2 := fun μ =>
    ⟨(hy μ).1, by linarith [(hy μ).2]⟩
  let O := fun j => move (-y) (link o e v g j)
  have hcell : ∀ j, tsupport (O j).2 ⊆ Cell ℓ (e / 4) (index m j) :=
    link_cell hm side he hg hb hy'
  have norm : ∀ i r, size r (O i).2 ≤ size r g :=
    fun i r => (size_shift _ _ r).trans (link_size i r)
  have ord := chain_dec (o := o) (v := v) he hg hb hc huw hu hw k
  have ord' := decreasing_move ord (-y)
  have gap' := (chain_gap (o := o) (v := v) he hg hb ε4 (gap.mono (min_le_right ρ δ)) hu hw k).shift (-y)
  beta_reduce
  rw [← val_move s ord (-y)]
  have split : (u ++ chain o e v g k ++ back (2 * k * e) w).map (move (-y)) =
      u.map (move (-y)) ++ (List.range k).map O ++ (back t w).map (move (-y)) := by
    rw [List.map_append,List.map_append,chain,List.map_map]; rfl
  rw [split] at ord' gap' ⊢
  rw [List.map_append] at place'
  have length : (u.map (move (-y)) ++ (back t w).map (move (-y))).length = q := by
    simpa [back] using len
  have key := mixed_le hℓ C cells ep Finset.subset_union_right ε4 hm ord'
    (size_pos hne (C.r A)) (B := B) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ gap'.sep ?_
  · rw [length] at key
    refine key.trans_eq ?_
    change X ^ (q + k) * max 1 (factor C κ₂ * B / X) ^ (q + q * m) = _ * X ^ k
    rw [pow_add]; ring
  · intro p hp
    obtain ⟨r,hr,heq,_⟩ := (place' _ hp).2
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,heq.symm⟩))
  · exact fun p hp => (place' p hp).1
  · intro p hp
    obtain ⟨r,hr,_,h⟩ := (place' _ hp).2
    exact (h _).trans (hB r (List.mem_cons_of_mem _ hr))
  · intro i
    change (link o e v g i).1 ∈ A
    unfold link
    split
    · exact hs
    · exact hv
  · exact fun i => ⟨_,hcell i⟩
  · exact fun i => norm i _
  · exact fun i => (norm i _).trans (hB (v,g) List.mem_cons_self)
  · intro i
    have ne : (tsupport (O i).2).Nonempty :=
      supp_nonempty (shift_ne (link_ne hne i) (-y))
    rw [cellOf_eq hℓ (by positivity) (hcell i) ne]
    simp [index]
  · have h := ((links_gap (o := o) (v := v) he hg hb k).shift (-y)).mono
      (show e / 4 ≤ e by linarith)
    rw [chain, List.map_map] at h
    exact h.sep

end Chain

open Chain in
/-- The growth factor depends only on the label, the cell constants and the link test. -/
theorem chainNode : ChainNode := by
  classical
  intro sp V _ _ o G ℓ hℓ s cells v
  obtain ⟨C,hC⟩ := cells
  let A : Finset V := {v, o.star v}
  have hM := zero_lt_one.trans_le (C.one_le A)
  refine ⟨C.M A * 4 ^ C.K A, C.K A, C.r A, by positivity, ?_⟩
  intro m e hm side he he1 g b hc hb hg u w huw hu hw
  have ord := fun a d (h : Decreasing (a ++ d)) (ha : Above a) (hd : Below d) =>
    chain_dec (o := o) (v := v) he hg hb hc h ha hd
  by_cases hne : g = 0
  · subst g
    exact zero_chain s v e _ (mul_nonneg (by positivity) (size_nonneg _ _)) (ord u w huw hu hw)
  have eq : C.M A * 4 ^ C.K A / e ^ C.K A = factor C ⟨A,e / 4⟩ := by
    change _ = C.M A / (e / 4) ^ C.K A
    rw [div_pow, div_div_eq_mul_div]
  rw [eq]
  let q := (u ++ w).length
  let ρ := e / (8 * ((q : ℝ) + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine refine_outer s sp hρ q (chain o e v g) (fun k => 2 * k * e) ord ?_ rfl huw hu hw
  intro a d len h ha hd small
  exact chain_small hℓ s C hC hm side he he1 (v := v) (A := A) (by simp [A]) (by simp [A])
    hc hne hb hg h ha hd len hρ (div_mul_cancel₀ _ (by positivity)) small

end
end TargetReconstruction.Periodic
