import TargetReconstruction.Periodic.CellEstimate

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Cell
open Function

variable {Λ : Type} {T : Type}

open scoped Classical in
/-- The fields of a word in the cell `n`. -/
def part (c : (Λ × Test) → Fin 4 → ℤ) (w : Word Λ) (n : Fin 4 → ℤ) : Word Λ := w.filter fun p => c p = n

theorem part_cons (c : (Λ × Test) → Fin 4 → ℤ) (p : (Λ × Test)) (w : Word Λ) (n : Fin 4 → ℤ) :
    part c (p :: w) n = if c p = n then p :: part c w n else part c w n := by
  unfold part; rw [List.filter_cons]; simp

theorem mem_part {c : (Λ × Test) → Fin 4 → ℤ} {w : Word Λ} {n : Fin 4 → ℤ} {p : (Λ × Test)} : p ∈ part c w n ↔ p ∈ w ∧ c p = n := by
  simp [part]

theorem sum_part (c : (Λ × Test) → Fin 4 → ℤ) (S : Finset (Fin 4 → ℤ)) : ∀ w : Word Λ, (∀ p ∈ w, c p ∈ S) →
    ∑ n ∈ S, ((part c w n : Word Λ) : Multiset (Λ × Test)) = (w : Multiset (Λ × Test)) := by
  intro w
  induction w with
  | nil => intro _; simp [part]
  | cons p w ih =>
    intro h
    have e : ∀ n, ((part c (p :: w) n : Word Λ) : Multiset (Λ × Test)) = (if c p = n then {p} else 0) + ((part c w n : Word Λ) : Multiset (Λ × Test)) := fun n => by
      rw [part_cons]; split
      · rfl
      · rw [zero_add]
    simp only [e]
    rw [Finset.sum_add_distrib, ih fun q hq => h q (List.mem_cons_of_mem _ hq), Finset.sum_ite_eq, if_pos (h p List.mem_cons_self)]
    rfl

theorem prod_part (c : (Λ × Test) → Fin 4 → ℤ) (S : Finset (Fin 4 → ℤ)) (A : (Fin 4 → ℤ) → ℝ) : ∀ w : Word Λ, (∀ p ∈ w, c p ∈ S) →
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
def tiling (ℓ : ℝ) (H : ℕ) (c : (Λ × Test) → Fin 4 → ℤ) (τ : (Fin 4 → ℤ) → T) (w : Word Λ) (n : Fin 4 → ℤ) : Piece Λ T :=
  if part c w (rep H n) = [] then (none, []) else (some (τ (rep H n)), (part c w (rep H n)).map (shiftM (-vec ℓ (rep H n))))

theorem exists_norm (r : ℕ) (w : Word Λ) : ∃ B : ℝ, ∀ p ∈ w, ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons p w ih =>
    obtain ⟨B, h⟩ := ih
    refine ⟨max B (size r p.2), fun q hq j hj => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (le_size hj _).trans (le_max_right _ _)
    · exact (h q hq j hj).trans (le_max_left _ _)

variable {θ : Fin 4 → Λ → Λ} {d : ℝ} {𝓛 : Finset Λ} {l : Word Λ → ℝ} {κ : T → Data Λ} {C : T → ℝ} {K : T → ℕ} {ℓ : ℝ}

/-- What is asked of a word: each field lies in its cell `c p`, away from the walls, has size 1 and a label of the kind of the cell, and
two fields in one cell have a distance. -/
structure Fits (κ : T → Data Λ) (ℓ : ℝ) (c : (Λ × Test) → Fin 4 → ℤ) (τ : (Fin 4 → ℤ) → T) (w : Word Λ) : Prop where
  lab : ∀ p ∈ w, p.1 ∈ (κ (τ (c p))).𝓥
  supp : ∀ p ∈ w, tsupport p.2 ⊆ Cell ℓ (κ (τ (c p))).ε (c p)
  norm : ∀ p ∈ w, ∀ j ≤ (κ (τ (c p))).r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1
  sep : w.Pairwise fun p q => c p = c q → Sep (κ (τ (c p))).ε p q

theorem tiling_ok {H : ℕ} {c : (Λ × Test) → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word Λ} (h : Fits κ ℓ c τ w) {r₀ : ℕ} {B : ℝ}
    (hB : ∀ p ∈ w, ∀ j ≤ r₀, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B) : Tiling H (Good κ w.length r₀ B ℓ) (tiling ℓ H c τ w) where
  per n q := by unfold tiling; rw [rep_per]
  kind n := by
    unfold tiling
    split
    · exact ⟨none, rfl, rfl⟩
    · next hne =>
      refine ⟨some (τ (rep H n)), rfl, by simpa using hne, ?_, ?_⟩
      · set m := rep H n
        have hu : UnitWord (κ (τ m)).𝓥 w.length (κ (τ m)).r (κ (τ m)).ε (Cell ℓ (κ (τ m)).ε m) (part c w m) :=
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
        exact (shift_norm _ _ _).trans (hB q (mem_part.1 hq).1 j hj)

theorem tiling_word {H : ℕ} {c : (Λ × Test) → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word Λ} (hc : ∀ p ∈ w, c p ∈ grid H) :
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
    rw [Function.comp_apply, shiftM_shiftM, add_neg_cancel, shiftM_zero]; rfl

/-- **Many fields in many cells.** -/
theorem Setup.word_le {H : ℕ} (b : Setup θ 𝓛 d H l κ C K ℓ) [Finite T] {r₀ K₀ : ℕ} {C₀ : ℝ} (hM : Many d l 𝓛 C₀ K₀ r₀)
    {c : (Λ × Test) → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word Λ} (h : Fits κ ℓ c τ w) (hc : ∀ p ∈ w, c p ∈ grid H) :
    l w ≤ (w.map fun p => (κ (τ (c p))).A).prod := by
  obtain ⟨B, hB⟩ := exists_norm r₀ w
  have ht := tiling_ok (H := H) h hB
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ (κ t).ε := by
    rcases isEmpty_or_nonempty T with h | h
    · exact ⟨1, one_pos, fun t => (h.false t).elim⟩
    · obtain ⟨t, ht⟩ := Finite.exists_min fun t => (κ t).ε
      exact ⟨_, (b.eps t).1, ht⟩
  have hn : Nice d e (tileWord ℓ H (tiling ℓ H c τ w)) :=
    (nice_tile (a := tiling ℓ H c τ w) b.pos b.side he fun n _ => by
      obtain ⟨t, ht⟩ := ht.kind n
      exact b.unit he' ht).2
  rw [b.lim.perm e _ _ he hn (tiling_word hc)]
  refine (b.tile_le hM ht).trans_eq ?_
  rw [← prod_part c (grid H) (fun n => (κ (τ n)).A) w hc]
  refine Finset.prod_congr rfl fun n hn => ?_
  unfold tiling
  rw [rep_of_mem hn]
  split
  · next e => rw [e]; simp [wt]
  · simp [wt]

end Cell

open Cell in
/-- The chessboard estimate for one torus with abstract labels. -/
theorem cellNode : CellNode := by
  intro Λ θ l d ℓ H 𝓛 laws hθ hℓ hH hd _ hM κ C K r sub stable eps many c w hw hc hs
  obtain ⟨C₀, K₀, r₀, hM⟩ := hM
  let τ : (Fin 4 → ℤ) → ↥(grid H) := fun n => ⟨rep H n, rep_mem hH n⟩
  let data : ↥(grid H) → Data Λ := fun n =>
    ⟨(κ n).labels, r n, (κ n).ε, Real.exp (|C n| * ℓ ^ 4) * max 1 (|C n| / (κ n).ε ^ K n)⟩
  have setup : Setup θ 𝓛 d H l data (fun n => C n) (fun n => K n) ℓ :=
    ⟨laws, fun n => stable n, hθ, fun n => sub n, hℓ, hd, hH, fun n => eps n,
      fun n => many n, fun _ => le_rfl⟩
  have he : ∀ p ∈ w, (τ (c p)).val = c p := fun p hp => rep_of_mem (mem_grid.2 (hc p hp))
  have fit : Fits data ℓ c τ w := by
    constructor
    · intro p hp
      change p.1 ∈ (κ (τ (c p)).val).labels
      rw [he p hp]
      exact hw.label p hp
    · intro p hp
      change tsupport p.2 ⊆ Cell ℓ (κ (τ (c p)).val).ε (c p)
      rw [he p hp]
      exact hw.supp p hp
    · intro p hp j hj
      change j ≤ r (τ (c p)).val at hj
      rw [he p hp] at hj
      exact (le_size hj _).trans (hs p hp)
    · refine hw.sep.imp_of_mem fun {p q} hp _ hpq hpq' => ?_
      change Sep (κ (τ (c p)).val).ε p q
      rw [he p hp]
      exact hpq hpq'
  refine (setup.word_le hM fit (fun p hp => mem_grid.2 (hc p hp))).trans_eq ?_
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  simp only [data, he p hp]

end
end TargetReconstruction.Periodic
