import TargetReconstruction.Periodic.ChainGeometry

/-! # Choosing the walls of the cells -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

/-- One of `q + 1` families of planes has the distance `d/2` from `q` given points. -/
theorem planes {ℓ d base : ℝ} {q : ℕ} (hd : 0 < d) (hq : (q + 1) * d ≤ ℓ) (L : List ℝ) (hL : L.length ≤ q) :
    ∃ y, base ≤ y ∧ y ≤ base + q * d ∧ ∀ c ∈ L, ∀ a : ℤ, d / 2 ≤ |c - y - ℓ * a| := by
  classical
  by_contra hcon
  push Not at hcon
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
theorem planes4 {ℓ d : ℝ} (base : Space) {q : ℕ} (hd : 0 < d) (hq : (q + 1) * d ≤ ℓ) (L : List Space) (hL : L.length ≤ q) :
    ∃ y : Space, (∀ μ, base μ ≤ y μ ∧ y μ ≤ base μ + q * d) ∧ ∀ c ∈ L, ∀ μ, ∀ a : ℤ, d / 2 ≤ |c μ - y μ - ℓ * a| := by
  choose y h1 h2 h3 using fun μ : Fin 4 => planes (base := base μ) hd hq (L.map fun c => c μ) (by rwa [List.length_map])
  exact ⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm y, fun μ => ⟨h1 μ, h2 μ⟩, fun c hc μ a => h3 μ _ (List.mem_map_of_mem hc) a⟩

/-- A small set that avoids the planes lies in one cell. -/
theorem in_cell {ℓ ρ ε : ℝ} (hℓ : 0 < ℓ) {X : Set Space} {c : Space} (hX : ∀ x ∈ X, ∀ μ, |x μ - c μ| ≤ ρ) (h : ∀ μ, ∀ a : ℤ, ρ + ε ≤ |c μ - ℓ * a|)
    : ∃ n, X ⊆ Cell ℓ ε n := by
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
def cellOf (ℓ : ℝ) (X : Set Space) (μ : Fin 4) : ℤ := if h : X.Nonempty then ⌊h.some μ / ℓ⌋ else 0

theorem cellOf_eq {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) {X : Set Space} {n : Fin 4 → ℤ} (h : X ⊆ Cell ℓ ε n) (hX : X.Nonempty) : cellOf ℓ X = n := by
  funext μ
  unfold cellOf
  rw [dif_pos hX, Int.floor_eq_iff, le_div_iff₀ hℓ, div_lt_iff₀ hℓ]
  have := h hX.some_mem μ
  constructor <;> linarith [this.1, this.2]

theorem sub_cellOf {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) {X : Set Space} (h : ∃ n, X ⊆ Cell ℓ ε n) : X ⊆ Cell ℓ ε (cellOf ℓ X) := by
  obtain ⟨n, hn⟩ := h
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact Set.empty_subset _
  · rwa [cellOf_eq hℓ hε hn hX]

/-- The field is supported within coordinate distance ρ of some point. -/
def Near (ρ : ℝ) (p : V × Test) : Prop := ∃ c : Space, ∀ x ∈ tsupport p.2, ∀ μ, |x μ - c μ| ≤ ρ

theorem exists_size (r : ℕ) (w : Word V) : ∃ B : ℝ, 0 < B ∧ ∀ p ∈ w, size r p.2 ≤ B := by
  induction w with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p w ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨max B (size r p.2), hB.trans_le (le_max_left _ _), fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_max_right _ _
    · exact (h _ hq).trans (le_max_left _ _)

/-- Choose a translation close to the prescribed one, uniformly in the shift of the last word. -/
theorem place {ℓ ρ ε : ℝ} {u v : Word V} {q : ℕ} (len : (u ++ v).length = q)
    (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hε : ε ≤ ρ) (hq : (q + 1) * (4 * ρ) ≤ ℓ)
    (small : ∀ p ∈ u ++ v, Near ρ p) (t : ℝ) (base : Space) :
    ∃ y : Space, (∀ μ, base μ ≤ y μ ∧ y μ ≤ base μ + q * (4 * ρ)) ∧
      ∀ p ∈ (u ++ back t v).map (move (-y)),
        (∃ n, tsupport p.2 ⊆ Cell ℓ ε n) ∧
        ∃ r ∈ u ++ v, p.1 = r.1 ∧ ∀ j, size j p.2 ≤ size j r.2 := by
  choose! c hcen using small
  let a := -t • e₃
  obtain ⟨y, y1, y2⟩ := planes4 base (by positivity) hq
    (u.map c ++ v.map fun p => c p + a) (by simpa using len.le)
  refine ⟨y, y1, fun p hp => ?_⟩
  obtain ⟨r, hr, d, rfl, hl⟩ : ∃ r ∈ u ++ v, ∃ d : Space,
      p = move (-y) (move d r) ∧ c r + d ∈ (u.map c ++ v.map fun p => c p + a) := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨s,List.mem_append_left _ hs,0,by rw [move_zero],by rw [add_zero]; exact List.mem_append_left _ (List.mem_map_of_mem hs)⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
      exact ⟨r,List.mem_append_right _ hr,a,rfl,List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩
  refine ⟨in_cell hℓ (ρ := ρ) (c := c r + d - y) (fun x hx μ => ?_) (fun μ n => ?_),
    r,hr,rfl,fun j => (size_shift _ _ j).trans (size_shift _ _ j)⟩
  · have := hcen r hr _ (shift_supp (shift_supp hx)) μ
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.neg_apply] at this
    rw [PiLp.sub_apply, PiLp.add_apply]
    convert this using 2; ring
  · rw [PiLp.sub_apply]
    exact le_trans (by linarith : ρ + ε ≤ 4 * ρ / 2) (y2 _ hl μ n)

def factor (C : Constants V) (κ : Kind V) : ℝ := C.M κ.labels / κ.ε ^ C.K κ.labels

theorem factor_pos (C : Constants V) {κ : Kind V} (h : 0 < κ.ε) : 0 < factor C κ :=
  div_pos (zero_lt_one.trans_le (C.one_le _)) (pow_pos h _)

theorem prod_nonneg' {f : V × Test → ℝ} {w : Word V} (h : ∀ p ∈ w, 0 ≤ f p) :
    0 ≤ (w.map f).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact h p hp

end Chain
end
end TargetReconstruction.Periodic

