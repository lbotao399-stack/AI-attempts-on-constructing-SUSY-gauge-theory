import Board.Slabs

/-!
# The growth of a chain

Between two words with labels of the notes and small supports the value of a chain of `k` fields is at most `D Xᵏ`, and `X` depends only on the field
of the chain (`slabs_le`). The planes are chosen new for each `k`; `D` does not depend on them.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

/-- The point with time `t` and the other coordinates of `c`. -/
def pt (t : ℝ) (c : Fin 4 → ℝ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 0 then t else c μ

theorem pt_apply (t : ℝ) (c : Fin 4 → ℝ) (μ : Fin 4) : pt t c μ = if μ = 0 then t else c μ := rfl

/-- A field with one center `c` and radius `ρ`. -/
def Near (ρ : ℝ) (p : Mark) : Prop := ∃ c : E4, ∀ x ∈ tsupport p.2, ∀ μ, |x μ - c μ| ≤ ρ

set_option maxHeartbeats 1000000 in
theorem slabs_le {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (L : Leaves P.R z D) (hT : SeamTranslation D) (hMF : ManyFields D)
    {m : ℕ} (hm : 0 < m) (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀))
    {M : ℕ} (hM : 0 < M) {e : ℝ} (hℓ : 2 * m * D.a₀ = 2 * M * e) (he : 0 < e) (he1 : e ≤ 1)
    {κ₁ : Kind} (hκ : κ₁.ε = e / 4) {C₁ : ℝ} {K₁ : ℕ} (h₁ : Constants D (2 * m * D.a₀) (fun _ : Unit => κ₁) (fun _ => C₁) fun _ => K₁)
    {W W' : Label} (hW : W ∈ κ₁.𝓥) (hW' : W' ∈ κ₁.𝓥) {g : Test} {b : E4} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0)
    (hc : HasCompactSupport g) (hne : (tsupport g).Nonempty) {N : ℝ} (hN : 0 < N) (hgN : ∀ j ≤ κ₁.r, SchwartzMap.seminorm ℂ 0 j g ≤ N)
    (s : Selection P.R) {G : Points} {o : Ops} (h : PointClauses s.S G o) (ht : TranslationClause G)
    {u v : Wd} (huv : Ordered (u ++ v)) (hu : ∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) (hv : ∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0)
    (lab : ∀ p ∈ u ++ v, p.1 ∈ D.G) (small : ∀ p ∈ u ++ v, Near (e / (8 * ((u ++ v).length + 1))) p) :
    ∃ B : ℝ, ∀ k : ℕ, ‖val s.S (u ++ slabs e W W' g k ++ later (2 * k * e) v)‖ ≤ B * (2 * κ₁.A * N) ^ k := by
  classical
  obtain ⟨𝓥, l1, l2, l3⟩ := exists_labels L.conventions (u ++ v) lab
  have q1 : ∀ V ∈ 𝓥 ∪ κ₁.𝓥, V ∈ D.G := fun V hV => (Finset.mem_union.1 hV).elim (l2 V) (h₁.lab () V)
  obtain ⟨C₂, K₂, r₂, hc₂⟩ := exists_const hMF (𝓥 ∪ κ₁.𝓥) q1
  obtain ⟨δ, hδ, hgap⟩ := exists_gap huv
  obtain ⟨B₀, hB₀, hB⟩ := exists_size r₂ ((W, g) :: (u ++ v))
  set q := (u ++ v).length with hq
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set ρ := e / (8 * ((q : ℝ) + 1)) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρe : ρ * (8 * ((q : ℝ) + 1)) = e := div_mul_cancel₀ _ (by positivity)
  have ρ4 : ρ ≤ e / 4 := by nlinarith
  have ε0 : 0 < min ρ δ := lt_min ρ0 hδ
  have ε4 : min ρ δ ≤ e / 4 := (min_le_left _ _).trans ρ4
  let κ₂ : Kind := ⟨𝓥 ∪ κ₁.𝓥, r₂, min ρ δ, Real.exp (|C₂| * (2 * m * D.a₀) ^ 4) * max 1 (|C₂| / min ρ δ ^ K₂)⟩
  let κ : Bool → Kind := fun t => cond t κ₂ κ₁
  have hκc : Constants D (2 * m * D.a₀) κ (fun t => cond t C₂ C₁) fun t => cond t K₂ K₁ := by
    constructor
    · rintro (_ | _)
      · exact h₁.lab ()
      · exact q1
    · rintro (_ | _) μ V hV
      · exact h₁.theta () μ V hV
      · exact (Finset.mem_union.1 hV).elim (fun hV => Finset.mem_union_left _ (l3 μ V hV)) fun hV => Finset.mem_union_right _ (h₁.theta () μ V hV)
    · rintro (_ | _)
      · exact h₁.eps ()
      · exact ⟨ε0, ε4.trans (by linarith)⟩
    · rintro (_ | _)
      · exact h₁.const ()
      · exact hc₂
    · rintro (_ | _)
      · exact h₁.factor ()
      · exact le_rfl
  have A1 : 0 < κ₁.A := zero_lt_one.trans_le (h₁.one_le ())
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have ℓ2 : 2 * e ≤ 2 * m * D.a₀ := by rw [hℓ]; nlinarith
  have ℓ0 : 0 < 2 * m * D.a₀ := by linarith
  choose! c hcen using small
  refine ⟨(2 * κ₁.A * N) ^ q * max 1 (2 * κ₂.A * B₀ / (2 * κ₁.A * N)) ^ (q + q * M), fun k => ?_⟩
  -- the planes
  have dq : (0 : ℝ) < 4 * ρ := by positivity
  obtain ⟨y, y1, y2⟩ := planes4 (ℓ := 2 * m * D.a₀) (pt (-(e / 4)) fun μ => b μ + 2 * m * D.a₀ / 2 - e / 4) (q := q) dq (by nlinarith)
    (u.map c ++ v.map fun p => c p + (2 * k * e) • e0) (by simp [hq])
  have y0 : |y 0| ≤ e / 4 := by
    have := y1 0
    rw [pt_apply, if_pos rfl] at this
    exact abs_le.2 ⟨this.1, by nlinarith [this.2]⟩
  have yμ : ∀ μ, μ ≠ 0 → |y μ - (b μ + 2 * m * D.a₀ / 2)| ≤ e / 4 := fun μ hμ => by
    have := y1 μ
    rw [pt_apply, if_neg hμ] at this
    exact abs_le.2 ⟨by linarith [this.1], by nlinarith [this.2]⟩
  -- the translated word
  have gap := chain_gap (W := W) (W' := W') he hg hb ε4 (hgap.mono (min_le_right ρ δ)) hu hv k
  have hcomp : ∀ p ∈ u ++ slabs e W W' g k ++ later (2 * k * e) v, HasCompactSupport p.2 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact huv.1 p (List.mem_append_left _ hp)
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact slab_compact hc j
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact compact_shift (huv.1 r (List.mem_append_right _ hr)) _
  have gap' := gap.shift (-y)
  have ord := gap.ordered ε0 hcomp
  have ord' : Ordered ((u ++ slabs e W W' g k ++ later (2 * k * e) v).map (shiftM (-y))) := gap'.ordered ε0 fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact compact_shift (hcomp r hr) _
  rw [← val_shift h ht ord (-y) ord']
  have split : (u ++ slabs e W W' g k ++ later (2 * k * e) v).map (shiftM (-y)) =
      u.map (shiftM (-y)) ++ (List.range k).map (fun j => shiftM (-y) (slab e W W' g j)) ++ (later (2 * k * e) v).map (shiftM (-y)) := by
    rw [List.map_append, List.map_append]; unfold slabs; rw [List.map_map]; rfl
  rw [split] at ord' gap' ⊢
  have len : (u.map (shiftM (-y)) ++ (later (2 * k * e) v).map (shiftM (-y))).length = q := by simp [hq, later]
  have mem : ∀ {p}, p ∈ u.map (shiftM (-y)) ++ (later (2 * k * e) v).map (shiftM (-y)) →
      ∃ r ∈ u ++ v, ∃ t : ℝ, p = shiftM (-y) (shiftM (t • e0) r) ∧ c r + t • e0 ∈ (u.map c ++ v.map fun p => c p + (2 * k * e) • e0) := fun {p} hp => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      refine ⟨r, List.mem_append_left _ hr, 0, by rw [zero_smul, shiftM_zero], List.mem_append_left _ ?_⟩
      rw [zero_smul, add_zero]; exact List.mem_map_of_mem hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact ⟨r, List.mem_append_right _ hr, 2 * k * e, rfl, List.mem_append_right _ (List.mem_map_of_mem (f := fun p => c p + (2 * k * e) • e0) hr)⟩
  have key := mixed_le L hT hMF hm hcells hκc Finset.subset_union_right (by show min ρ δ ≤ κ₁.ε; rw [hκ]; exact ε4) hM ord' hN hB₀
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · rw [len] at key
    refine key.trans_eq ?_
    show (2 * κ₁.A * N) ^ (q + k) * max 1 (2 * κ₂.A * B₀ / (2 * κ₁.A * N)) ^ (q + q * M) = _
    rw [pow_add]; ring
  · intro p hp
    obtain ⟨r, hr, t, rfl, -⟩ := mem hp
    exact Finset.mem_union_left _ (l1 r hr)
  · intro p hp
    obtain ⟨r, hr, t, rfl, hl⟩ := mem hp
    refine in_cell ℓ0 (ρ := ρ) (c := c r + t • e0 - y) (fun x hx μ => ?_) fun μ a => ?_
    · have := hcen r hr _ (shiftT_supp (shiftT_supp hx)) μ
      rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.neg_apply] at this
      rw [PiLp.sub_apply, PiLp.add_apply]
      convert this using 2; ring
    · have := y2 _ hl μ a
      rw [PiLp.sub_apply]
      show ρ + min ρ δ ≤ _
      linarith [min_le_left ρ δ]
  · intro p hp j hj
    obtain ⟨r, hr, t, rfl, -⟩ := mem hp
    exact ((shiftT_norm _ _ j).trans (shiftT_norm _ _ j)).trans (hB r (List.mem_cons_of_mem _ hr) j hj)
  · intro j
    rcases slab_label (e := e) (W := W) (W' := W') (g := g) j with h | h
    · show (slab e W W' g j).1 ∈ κ₁.𝓥; rw [h]; exact hW
    · show (slab e W W' g j).1 ∈ κ₁.𝓥; rw [h]; exact hW'
  · intro j
    refine in_cell ℓ0 (ρ := e / 4) (c := tm e j • e0 + b - y) (fun x hx μ => ?_) fun μ a => ?_
    · have := slab_supp hg hb j _ (shiftT_supp hx) μ
      rw [PiLp.sub_apply, PiLp.neg_apply] at this
      rw [PiLp.sub_apply]
      convert this using 2; ring
    · show e / 4 + κ₁.ε ≤ _
      rw [hκ, PiLp.sub_apply, PiLp.add_apply, e0_apply]
      by_cases hμ : μ = 0
      · subst hμ
        rw [if_pos rfl, hb, add_zero, hℓ]; exact far_time he y0 j a
      · rw [if_neg hμ, zero_add]; exact far_space ℓ2 he (yμ μ hμ) a
  · exact fun i j hj => ((shiftT_norm _ _ j).trans (slab_norm i j)).trans (hgN j hj)
  · exact fun i j hj => ((shiftT_norm _ _ j).trans (slab_norm i j)).trans (hB (W, g) List.mem_cons_self j hj)
  · intro i
    have ne : (tsupport (shiftM (-y) (slab e W W' g i)).2).Nonempty := tsupport_shift _ (slab_nonempty hne i)
    unfold cellOf
    rw [dif_pos ne]
    refine time_cell hM hℓ he y0 i ?_
    have h1 := slab_time hg hb i _ (shiftT_supp ne.some_mem)
    rw [PiLp.sub_apply, PiLp.neg_apply, sub_neg_eq_add] at h1
    exact h1
  · exact gap'.sep
  · have := ((slabs_gap (W := W) (W' := W') he hg hb k).shift (-y)).mono (show κ₁.ε ≤ e by rw [hκ]; linarith)
    unfold slabs at this
    rw [List.map_map] at this
    exact this.sep

end Board
