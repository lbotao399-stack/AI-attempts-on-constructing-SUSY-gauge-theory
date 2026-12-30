import Board.Period
import Board.Form

/-!
# Cells and planes

Planes that avoid finitely many small sets exist by counting (`planes`). Then each small set lies in one cell. The bound `val_le` is stated again for
fields of any size, with the cell of a field read off from its support (`val_le_size`).
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

/-- One of `q + 1` families of planes has the distance `d/2` from `q` given points. -/
theorem planes {ℓ d base : ℝ} {q : ℕ} (hd : 0 < d) (hq : (q + 1) * d ≤ ℓ) (L : List ℝ) (hL : L.length ≤ q) :
    ∃ y, base ≤ y ∧ y ≤ base + q * d ∧ ∀ c ∈ L, ∀ a : ℤ, d / 2 ≤ |c - y - ℓ * a| := by
  classical
  by_contra hcon
  push_neg at hcon
  have h : ∀ j ∈ Finset.range (q + 1), ∃ c ∈ L.toFinset, ∃ a : ℤ, |c - (base + j * d) - ℓ * a| < d / 2 := fun j hj => by
    have hj' : (j : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    obtain ⟨c, hc, a, ha⟩ := hcon (base + j * d) (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) (by nlinarith)
    exact ⟨c, List.mem_toFinset.2 hc, a, ha⟩
  choose! c hc a ha using h
  obtain ⟨j, hj, j', hj', hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; exact Nat.lt_succ_iff.2 ((List.toFinset_card_le L).trans hL)) hc
  have h1 := abs_lt.1 (ha j hj)
  have h2 := abs_lt.1 (ha j' hj')
  rw [e] at h1
  have b1 : (j : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have b2 : (j' : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
  have b3 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have b4 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) hq
  rcases lt_trichotomy (a j) (a j') with l | l | l
  · have l' : (a j : ℝ) + 1 ≤ a j' := by exact_mod_cast l
    nlinarith
  · rw [l] at h1
    rcases lt_or_gt_of_ne hne with k | k
    · have k' : (j : ℝ) + 1 ≤ j' := by exact_mod_cast k
      nlinarith
    · have k' : (j' : ℝ) + 1 ≤ j := by exact_mod_cast k
      nlinarith
  · have l' : (a j' : ℝ) + 1 ≤ a j := by exact_mod_cast l
    nlinarith

/-- The same on four axes. -/
theorem planes4 {ℓ d : ℝ} (base : E4) {q : ℕ} (hd : 0 < d) (hq : (q + 1) * d ≤ ℓ) (L : List E4) (hL : L.length ≤ q) :
    ∃ y : E4, (∀ μ, base μ ≤ y μ ∧ y μ ≤ base μ + q * d) ∧ ∀ c ∈ L, ∀ μ, ∀ a : ℤ, d / 2 ≤ |c μ - y μ - ℓ * a| := by
  choose y h1 h2 h3 using fun μ : Fin 4 => planes (base := base μ) hd hq (L.map fun c => c μ) (by rwa [List.length_map])
  exact ⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm y, fun μ => ⟨h1 μ, h2 μ⟩, fun c hc μ a => h3 μ _ (List.mem_map_of_mem hc) a⟩

/-- A small set that avoids the planes lies in one cell. -/
theorem in_cell {ℓ ρ ε : ℝ} (hℓ : 0 < ℓ) {X : Set E4} {c : E4} (hX : ∀ x ∈ X, ∀ μ, |x μ - c μ| ≤ ρ) (h : ∀ μ, ∀ a : ℤ, ρ + ε ≤ |c μ - ℓ * a|)
    : ∃ n, X ⊆ cell ℓ ε n := by
  refine ⟨fun μ => ⌊c μ / ℓ⌋, fun x hx μ => ?_⟩
  have h1 := Int.floor_le (c μ / ℓ)
  have h2 := Int.lt_floor_add_one (c μ / ℓ)
  rw [le_div_iff₀ hℓ] at h1
  rw [div_lt_iff₀ hℓ] at h2
  have h3 := h μ ⌊c μ / ℓ⌋
  have h4 := h μ (⌊c μ / ℓ⌋ + 1)
  rw [abs_of_nonneg (by linarith)] at h3
  rw [abs_of_nonpos (by push_cast; linarith)] at h4
  push_cast at h4
  have h5 := abs_le.1 (hX x hx μ)
  constructor <;> linarith [h5.1, h5.2]

open scoped Classical in
/-- The cell of a set. -/
def cellOf (ℓ : ℝ) (X : Set E4) (μ : Fin 4) : ℤ := if h : X.Nonempty then ⌊h.some μ / ℓ⌋ else 0

theorem cellOf_eq {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) {X : Set E4} {n : Fin 4 → ℤ} (h : X ⊆ cell ℓ ε n) (hX : X.Nonempty) : cellOf ℓ X = n := by
  funext μ
  unfold cellOf
  rw [dif_pos hX, Int.floor_eq_iff, le_div_iff₀ hℓ, div_lt_iff₀ hℓ]
  have := h hX.some_mem μ
  constructor <;> linarith [this.1, this.2]

theorem sub_cellOf {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) {X : Set E4} (h : ∃ n, X ⊆ cell ℓ ε n) : X ⊆ cell ℓ ε (cellOf ℓ X) := by
  obtain ⟨n, hn⟩ := h
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact Set.empty_subset _
  · rwa [cellOf_eq hℓ hε hn hX]

theorem tsupport_scale {c : ℂ} (hc : c ≠ 0) (f : Test) : tsupport (c • f) = tsupport f := by
  have : support (c • f : Test) = support f := support_const_smul_of_ne_zero c (f : E4 → ℂ) hc
  unfold tsupport; rw [this]

theorem scale_ordered {c : Mark → ℂ} {w : Wd} (hc : ∀ p, c p ≠ 0) (h : Ordered w) : Ordered (w.map (scaleM c)) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    show IsCompact (tsupport (c q • q.2 : Test)); rw [tsupport_scale (hc q)]; exact h.1 q hq
  · rw [List.pairwise_map]
    refine h.2.imp fun {p q} hpq => ?_
    show ∀ x ∈ tsupport (c p • p.2 : Test), ∀ y ∈ tsupport (c q • q.2 : Test), _
    rw [tsupport_scale (hc p), tsupport_scale (hc q)]; exact hpq

theorem val_scale {P : Programme} (s : Selection P.R) {c : Mark → ℂ} {w : Wd} (hc : ∀ p, c p ≠ 0) (h : Ordered w) :
    val s.S (w.map (scaleM c)) = (w.map c).prod * val s.S w := by
  obtain ⟨b₁, a₁, l₁⟩ := val_limit s h
  obtain ⟨b₂, a₂, l₂⟩ := val_limit s (scale_ordered hc h)
  refine tendsto_nhds_unique l₂ ((l₁.const_mul _).congr' ?_)
  filter_upwards [a₁, a₂] with i a₁ a₂
  exact tendsto_nhds_unique ((a₁.const_mul _).congr fun N => (corrW_scale _ _ _ _ _).symm) a₂

/-- `val_le` for fields of any size. -/
theorem val_le_size {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (L : Leaves P.R z D) (hT : SeamTranslation D) (hM : ManyFields D)
    {T : Type} [Finite T] {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {m : ℕ} (hm : 0 < m)
    (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀)) (h : Constants D (2 * m * D.a₀) κ C K)
    {τ : (Fin 4 → ℤ) → T} {w : Wd} (ho : Ordered w) {B : Mark → ℝ} (hB : ∀ p, 0 < B p)
    (h1 : ∀ p ∈ w, p.1 ∈ (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).𝓥)
    (h2 : ∀ p ∈ w, tsupport p.2 ⊆ cell (2 * m * D.a₀) (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).ε (cellOf (2 * m * D.a₀) (tsupport p.2)))
    (h3 : ∀ p ∈ w, ∀ j ≤ (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B p)
    (h4 : w.Pairwise fun p q => cellOf (2 * m * D.a₀) (tsupport p.2) = cellOf (2 * m * D.a₀) (tsupport q.2) →
      BoundsSplit.Sep (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).ε p q) (s : Selection P.R) :
    ‖val s.S w‖ ≤ (w.map fun p => B p * (2 * (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).A)).prod := by
  let c : Mark → ℂ := fun p => ((B p)⁻¹ : ℝ)
  have hc : ∀ p, c p ≠ 0 := fun p => Complex.ofReal_ne_zero.2 (inv_pos.2 (hB p)).ne'
  have ts : ∀ p, tsupport (scaleM c p).2 = tsupport p.2 := fun p => tsupport_scale (hc p) p.2
  have fits : Fits κ (2 * m * D.a₀) (fun p => cellOf (2 * m * D.a₀) (tsupport p.2)) τ (w.map (scaleM c)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; rw [ts]; exact h1 q hq
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; rw [ts]; exact h2 q hq
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; rw [ts]
      intro j hj
      show SchwartzMap.seminorm ℂ 0 j (c q • q.2) ≤ 1
      rw [map_smul_eq_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (hB q).le, inv_mul_le_one₀ (hB q)]
      exact h3 q hq j hj
    · rw [List.pairwise_map]
      refine h4.imp fun {p q} hpq => ?_
      beta_reduce
      unfold BoundsSplit.Sep at hpq ⊢
      rw [ts, ts]; exact hpq
  have key := val_le L hT hM hm hcells h fits (timeOrdered_iff.2 (scale_ordered hc ho)) s
  rw [val_scale s hc ho, norm_mul, List.map_map] at key
  have e : ∀ v : Wd, (v.map B).prod * ‖(v.map c).prod‖ = 1 := fun v => by
    induction v with
    | nil => simp
    | cons p v ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hB p)).le]
      calc _ = (B p * (B p)⁻¹) * ((v.map B).prod * ‖(v.map c).prod‖) := by ring
        _ = 1 := by rw [ih, mul_inv_cancel₀ (hB p).ne', one_mul]
  have key := mul_le_mul_of_nonneg_left key (prod_nonneg' (w := w) fun p _ => (hB p).le)
  rw [← mul_assoc, e, one_mul, ← List.prod_map_mul] at key
  refine key.trans_eq (congrArg _ (List.map_congr_left fun p _ => ?_))
  rw [comp_apply]
  rw [ts]

end Board
