import Board.Operator

/-!
# The bound of one operator

The proof of the leaf `Chessboard`. For a label of the notes the test function is a sum of pieces of size `e/4`, where `e` is comparable to the distance
`ε` (`piece_le`, `label_le`). Then sums of labels.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes ComplexConjugate

noncomputable section
namespace Board

section
variable {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr}

/-- The growth of a chain between all words. -/
theorem chain_le (L : Leaves P.R z D) (hT : SeamTranslation D) (hMF : ManyFields D)
    {m : ℕ} (hm : 0 < m) (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀))
    {M : ℕ} (hM : 0 < M) {e : ℝ} (hℓ : 2 * m * D.a₀ = 2 * M * e) (he : 0 < e) (he1 : e ≤ 1)
    {κ₁ : Kind} (hκ : κ₁.ε = e / 4) {C₁ : ℝ} {K₁ : ℕ} (h₁ : Constants D (2 * m * D.a₀) (fun _ : Unit => κ₁) (fun _ => C₁) fun _ => K₁)
    {W : Label} (hW : W ∈ κ₁.𝓥) {g : Test} {b : E4} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0)
    (hc : HasCompactSupport g) (hne : (tsupport g).Nonempty) {N : ℝ} (hN : 0 < N) (hgN : ∀ j ≤ κ₁.r, SchwartzMap.seminorm ℂ 0 j g ≤ N)
    (s : Selection P.R) {G : Points} {o : Ops} (h : PointClauses s.S G o) (ht : TranslationClause G) (hA : D.θ 0 W - o.star W ∈ null G)
    (u v : Wd) (huv : Ordered (u ++ v)) (hu : ∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) (hv : ∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) :
    Bd (2 * κ₁.A * N) fun k => val s.S (u ++ slabs e W (o.star W) g k ++ later (2 * k * e) v) := by
  have h1 := chain_refine s (X := 2 * κ₁.A * N) (W := W) (W' := D.θ 0 W) L.conventions.span he hg hb hc (ρ := e / (8 * ((u ++ v).length + 1)))
    (by positivity) (u ++ v).length (fun u' v' hn o' hu' hv' l1 l2 =>
      slabs_le L hT hMF hm hcells hM hℓ he he1 hκ h₁ hW (h₁.theta () 0 W hW) hg hb hc hne hN hgN s h ht o' hu' hv' l1 (by rwa [hn])) rfl huv hu hv
  obtain ⟨B, hB⟩ := h1
  refine ⟨B, fun k => ?_⟩
  obtain ⟨δ, h0, hgap⟩ := exists_gap huv
  have ord : Ordered (u ++ slabs e W (D.θ 0 W) g k ++ later (2 * k * e) v) :=
    (chain_gap he hg hb (min_le_left _ _) (hgap.mono (min_le_right (e / 4) δ)) hu hv k).ordered (lt_min (by linarith) h0) fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · exact huv.1 p (List.mem_append_left _ hp)
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact slab_compact hc j
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact compact_shift (huv.1 r (List.mem_append_right _ hr)) _
  have rfl' : ∀ w : Wd, Same G w w := fun w => List.forall₂_same.2 fun p _ => ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
  have same : Same G (slabs e W (D.θ 0 W) g k) (slabs e W (o.star W) g k) := by
    unfold Same slabs
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun j _ => ?_
    unfold slab
    by_cases hj : Even j
    · rw [if_pos hj, if_pos hj]; exact ⟨rfl, hA⟩
    · rw [if_neg hj, if_neg hj]; exact ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
  beta_reduce
  rw [(val_same s h (List.rel_append (List.rel_append (rfl' u) same) (rfl' _)) ord).2]
  exact hB k

variable (s : Selection P.R) {G : Points} {o : Ops} (h : PointClauses s.S G o) (hr : ReflectionClauses s.S G o) (ht : TranslationClause G)

/-- Sums of words as finitely supported functions. -/
theorem form_eq {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos) (K : Fin m → Pos) :
    IP s o (∑ i, Finsupp.single (F i) (c i)) (∑ j, Finsupp.single (K j) (d j)) = ∑ i, ∑ j, conj (c i) * d j * ip s o (F i).1 (K j).1 := by
  classical
  unfold IP
  rw [← Finsupp.sum_finset_sum_index]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_single_index]
    · rw [← Finsupp.sum_finset_sum_index]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.sum_single_index]; simp
      · intro j; simp
      · intro j a b; ring
    · simp
  · intro i; simp
  · intro i a b
    rw [← Finsupp.sum_add]; refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce; rw [map_add]; ring

include h hr ht

/-- One piece of the test function, at the time `t`. -/
theorem piece_le {e ε t : ℝ} (he : 0 < e) (h1 : e ≤ ε + t) (h2 : e + t ≤ ε) {W : Label} {g : Test} {b : E4}
    (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - (t • e0 + b) μ| ≤ e / 4) (hb : b 0 = 0) (hc : HasCompactSupport g) {X : ℝ} (hX : 0 ≤ X)
    (H : ∀ u v : Wd, Ordered (u ++ v) → (∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) → (∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) →
      Bd X fun k => val s.S (u ++ slabs e W (o.star W) (shiftT ((-t) • e0) g) k ++ later (2 * k * e) v))
    {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos) (K : Fin m → Pos) :
    ‖∑ i, ∑ j, conj (c i) * d j * val s.S (rf o (later ε (F i).1) ++ (W, g) :: later ε (K j).1)‖ ≤
      X * √(∑ i, ∑ j, conj (c i) * c j * ip s o (F i).1 (F j).1).re * √(∑ i, ∑ j, conj (d i) * d j * ip s o (K i).1 (K j).1).re := by
  classical
  have hg' : ∀ x ∈ tsupport (shiftT ((-t) • e0) g), ∀ μ, |x μ - b μ| ≤ e / 4 := fun x hx μ => by
    have := hg _ (shiftT_supp hx) μ
    rw [PiLp.sub_apply, PiLp.add_apply, neg_smul, PiLp.neg_apply] at this
    convert this using 2; ring
  have hc' : HasCompactSupport (shiftT ((-t) • e0) g) := compact_shift hc _
  have t1 : 0 ≤ ε + t - e := by linarith
  have t2 : 0 ≤ ε - t - e := by linarith
  set x : Pos →₀ ℂ := ∑ i, Finsupp.single (F i) (c i) with hx
  set y : Pos →₀ ℂ := ∑ j, Finsupp.single (K j) (d j) with hy
  let A : Pos → Pos := fun w => ⟨opW e W (shiftT ((-t) • e0) g) w.1, opW_positive he hg' hb hc' w.2⟩
  have e1 : ∑ i, ∑ j, conj (c i) * d j * val s.S (rf o (later ε (F i).1) ++ (W, g) :: later ε (K j).1) =
      IP s o (x.mapDomain (Pos.later _ t1)) ((y.mapDomain (Pos.later _ t2)).mapDomain A) := by
    have m1 : x.mapDomain (Pos.later _ t1) = ∑ i, Finsupp.single (Pos.later _ t1 (F i)) (c i) := by
      rw [hx, Finsupp.mapDomain_finset_sum]; simp only [Finsupp.mapDomain_single]
    have m2 : (y.mapDomain (Pos.later _ t2)).mapDomain A = ∑ j, Finsupp.single (A (Pos.later _ t2 (K j))) (d j) := by
      rw [hy, Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_finset_sum]; simp only [Finsupp.mapDomain_single]
    rw [m1, m2, form_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    have o1 : Ordered (rf o (later (ε + t - e) (F i).1) ++ opW e W (shiftT ((-t) • e0) g) (later (ε - t - e) (K j).1)) :=
      join_ordered (Pos.later _ t1 (F i)).2 (A (Pos.later _ t2 (K j))).2
    have e2 : later (t - e) (rf o (later (ε + t - e) (F i).1) ++ opW e W (shiftT ((-t) • e0) g) (later (ε - t - e) (K j).1)) =
        rf o (later ε (F i).1) ++ (W, g) :: later ε (K j).1 := by
      rw [later_append, rf_later, rf_later, later_later, show t - e + -(ε + t - e) = -ε by ring]
      refine congrArg _ ?_
      show shiftM _ (shiftM _ (shiftM ((-t) • e0) (W, g))) :: later _ (later _ (later _ _)) = _
      rw [shiftM_shiftM, shiftM_shiftM, later_later, later_later, ← add_smul, ← add_smul, show t - e + e + -t = 0 by ring, zero_smul, shiftM_zero,
        show t - e + 2 * e + (ε - t - e) = ε by ring]
    rw [← e2]
    exact val_shift h ht o1 _ (later_ordered o1)
  rw [e1]
  have b1 := cs s h hr (x.mapDomain (Pos.later _ t1)) ((y.mapDomain (Pos.later _ t2)).mapDomain A)
  have b2 := contract s h hr ht t1 x
  have b3 := op_le s h hr ht he hg' hb hc' H (y.mapDomain (Pos.later _ t2))
  have b4 := contract s h hr ht t2 y
  rw [← form_eq s c c F F, ← form_eq s d d K K, ← hx, ← hy]
  have n1 := IP_nonneg s hr x
  have n2 := IP_nonneg s hr y
  have b5 : ‖IP s o (x.mapDomain (Pos.later _ t1)) ((y.mapDomain (Pos.later _ t2)).mapDomain A)‖ ^ 2 ≤
      (X * √(IP s o x x).re * √(IP s o y y).re) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt n1, Real.sq_sqrt n2]
    refine b1.trans ((mul_le_mul b2 (b3.trans (mul_le_mul_of_nonneg_left b4 (sq_nonneg X))) (IP_nonneg s hr _) n1).trans_eq ?_)
    ring
  exact le_of_sq_le_sq b5 (by positivity)

end
end Board
