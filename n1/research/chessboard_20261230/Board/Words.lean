import Board.Cells

/-!
# The bound of one word

A word whose fields lie in cells of the torus is the word of a tiling. So its value is at most the product of the factors of its fields (`word_le`).
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

variable {tr : Trajectory} {T : Type}

open scoped Classical in
/-- The fields of a word in the cell `n`. -/
def part (c : Mark → Fin 4 → ℤ) (w : Word) (n : Fin 4 → ℤ) : Word := w.filter fun p => c p = n

theorem part_cons (c : Mark → Fin 4 → ℤ) (p : Mark) (w : Word) (n : Fin 4 → ℤ) :
    part c (p :: w) n = if c p = n then p :: part c w n else part c w n := by
  unfold part; rw [List.filter_cons]; simp

theorem mem_part {c : Mark → Fin 4 → ℤ} {w : Word} {n : Fin 4 → ℤ} {p : Mark} : p ∈ part c w n ↔ p ∈ w ∧ c p = n := by
  simp [part]

theorem sum_part (c : Mark → Fin 4 → ℤ) (S : Finset (Fin 4 → ℤ)) : ∀ w : Word, (∀ p ∈ w, c p ∈ S) →
    ∑ n ∈ S, ((part c w n : Word) : Multiset Mark) = (w : Multiset Mark) := by
  intro w
  induction w with
  | nil => intro _; simp [part]
  | cons p w ih =>
    intro h
    have e : ∀ n, ((part c (p :: w) n : Word) : Multiset Mark) = (if c p = n then {p} else 0) + ((part c w n : Word) : Multiset Mark) := fun n => by
      rw [part_cons]; split
      · rfl
      · rw [zero_add]
    simp only [e]
    rw [Finset.sum_add_distrib, ih fun q hq => h q (List.mem_cons_of_mem _ hq), Finset.sum_ite_eq, if_pos (h p List.mem_cons_self)]
    rfl

theorem prod_part (c : Mark → Fin 4 → ℤ) (S : Finset (Fin 4 → ℤ)) (A : (Fin 4 → ℤ) → ℝ) : ∀ w : Word, (∀ p ∈ w, c p ∈ S) →
    ∏ n ∈ S, A n ^ (part c w n).length = (w.map fun p => A (c p)).prod := by
  intro w
  induction w with
  | nil => intro _; simp [part]
  | cons p w ih =>
    intro h
    have e : ∀ n, A n ^ (part c (p :: w) n).length = (if c p = n then A n else 1) * A n ^ (part c w n).length := fun n => by
      rw [part_cons]; split
      · rw [List.length_cons, pow_succ, mul_comm]
      · rw [one_mul]
    simp only [e]
    rw [Finset.prod_mul_distrib, ih fun q hq => h q (List.mem_cons_of_mem _ hq), Finset.prod_ite_eq, if_pos (h p List.mem_cons_self)]
    rfl

open scoped Classical in
/-- The tiling of a word. -/
def tiling (ℓ : ℝ) (H : ℕ) (c : Mark → Fin 4 → ℤ) (τ : (Fin 4 → ℤ) → T) (w : Word) (n : Fin 4 → ℤ) : Piece T :=
  if part c w (rep H n) = [] then (none, []) else (some (τ (rep H n)), (part c w (rep H n)).map (shiftM (-vec ℓ (rep H n))))

theorem exists_norm (r : ℕ) (w : Word) : ∃ B : ℝ, ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons p w ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨max B ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2), fun q hq j hj => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (le_norms hj _).trans (le_max_right _ _)
    · exact (h q hq j hj).trans (le_max_left _ _)

variable {D : Notes tr} {𝓛 : Finset Label} {i : ℕ} {l : Word → ℝ} {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {ℓ : ℝ}

/-- What is asked of a word: each field lies in its cell `c p`, away from the walls, has size 1 and a label of the kind of the cell, and
two fields in one cell have a distance. -/
structure Fits (κ : T → Kind) (ℓ : ℝ) (c : Mark → Fin 4 → ℤ) (τ : (Fin 4 → ℤ) → T) (w : Word) : Prop where
  lab : ∀ p ∈ w, p.1 ∈ (κ (τ (c p))).𝓥
  supp : ∀ p ∈ w, tsupport p.2 ⊆ cell ℓ (κ (τ (c p))).ε (c p)
  norm : ∀ p ∈ w, ∀ j ≤ (κ (τ (c p))).r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1
  sep : w.Pairwise fun p q => c p = c q → Sep (κ (τ (c p))).ε p q

theorem Fits.sublist {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w w' : Word} (h : Fits κ ℓ c τ w) (hs : w'.Sublist w) : Fits κ ℓ c τ w' :=
  ⟨fun p hp => h.lab p (hs.subset hp), fun p hp => h.supp p (hs.subset hp), fun p hp => h.norm p (hs.subset hp), h.sep.sublist hs⟩

theorem tiling_ok {H : ℕ} {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word} (h : Fits κ ℓ c τ w) {r₀ : ℕ} {B : ℝ}
    (hB : ∀ p ∈ w, ∀ j ≤ r₀, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B) : Tiling H (Good κ w.length r₀ B ℓ) (tiling ℓ H c τ w) where
  per n q := by unfold tiling; rw [rep_per]
  kind n := by
    unfold tiling
    split
    · exact ⟨none, rfl, rfl⟩
    · next hne =>
      refine ⟨some (τ (rep H n)), rfl, by simpa using hne, ?_, ?_⟩
      · set m := rep H n
        have hu : UnitWord (κ (τ m)).𝓥 w.length (κ (τ m)).r (κ (τ m)).ε (cell ℓ (κ (τ m)).ε m) (part c w m) :=
          ⟨List.length_filter_le _ _, fun p hp => by obtain ⟨hp, e⟩ := mem_part.1 hp; rw [← e]; exact h.lab p hp,
            fun p hp => by obtain ⟨hp, e⟩ := mem_part.1 hp; have := h.supp p hp; rwa [e] at this,
            fun p hp => by obtain ⟨hp, e⟩ := mem_part.1 hp; have := h.norm p hp; rwa [e] at this,
            (h.sep.sublist (List.filter_sublist (l := w))).imp_of_mem fun {p q} hp hq hpq => by
              have hp := (mem_part.1 hp).2
              have hq := (mem_part.1 hq).2
              rw [← hp]; exact hpq (hp.trans hq.symm)⟩
        refine hu.shift _ fun x hx μ => ?_
        have := hx μ
        rw [PiLp.sub_apply, PiLp.neg_apply, vec_apply] at this
        simp only [Pi.zero_apply]; push_cast
        constructor <;> linarith [this.1, this.2]
      · intro p hp j hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact (shiftT_norm _ _ _).trans (hB q (mem_part.1 hq).1 j hj)

theorem tiling_word {H : ℕ} {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word} (hc : ∀ p ∈ w, c p ∈ grid H) :
    (tileWord ℓ H (tiling ℓ H c τ w)).Perm w := by
  rw [← Multiset.coe_eq_coe, tileWord, coe_flatMap, ← sum_part c (grid H) w hc]
  refine Finset.sum_congr rfl fun n hn => congrArg _ ?_
  unfold tiling
  rw [rep_of_mem hn]
  split
  · next e => rw [e]; rfl
  · unfold place
    rw [List.map_map]
    refine (List.map_congr_left fun p _ => ?_).trans (List.map_id _)
    rw [comp_apply, shiftM_shiftM, add_neg_cancel, shiftM_zero]; rfl

/-- **Many fields in many cells.** -/
theorem Setup.word_le {H : ℕ} (b : Setup D 𝓛 i H l κ C K ℓ) [Finite T] {r₀ K₀ : ℕ} {C₀ : ℝ} (hM : Many tr 𝓛 C₀ K₀ r₀ i l)
    {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word} (h : Fits κ ℓ c τ w) (hc : ∀ p ∈ w, c p ∈ grid H) :
    ∃ δ, 0 < δ ∧ Nice tr 𝓛 i δ w ∧ l w ≤ (w.map fun p => (κ (τ (c p))).A).prod := by
  obtain ⟨B, hB⟩ := exists_norm r₀ w
  have ht := tiling_ok (H := H) h hB
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ (κ t).ε := by
    rcases isEmpty_or_nonempty T with h | h
    · exact ⟨1, one_pos, fun t => (h.false t).elim⟩
    · obtain ⟨t, ht⟩ := Finite.exists_min fun t => (κ t).ε
      exact ⟨_, (b.eps t).1, ht⟩
  have hn : Nice tr 𝓛 i e (tileWord ℓ H (tiling ℓ H c τ w)) := nice_tile b.pos b.side he fun n _ => by
    obtain ⟨t, ht⟩ := ht.kind n; exact b.unit he' ht
  refine ⟨e, he, hn.perm (tiling_word hc), ?_⟩
  rw [← b.lim.perm e _ _ he hn (tiling_word hc)]
  refine (b.tile_le hM ht).trans_eq ?_
  rw [← prod_part c (grid H) (fun n => (κ (τ n)).A) w hc]
  refine Finset.prod_congr rfl fun n hn => ?_
  unfold tiling
  rw [rep_of_mem hn]
  split
  · next e => rw [e]; simp [wt]
  · simp [wt]

end Board
