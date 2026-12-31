import TargetReconstruction.Periodic.CellPieces

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Cell
open Function

variable {Λ : Type} {T : Type}

theorem cell_flip {ℓ δ : ℝ} {μ : Fin 4} {n : Fin 4 → ℤ} {x : Space} (h : mirror μ x ∈ Cell ℓ δ n) : x ∈ Cell ℓ δ (flipCell μ n) := by
  intro ν
  have := h ν
  rw [mirror_apply] at this
  simp only [flipCell]
  split at this
  · next e =>
    rw [if_pos e]; push_cast
    constructor <;> nlinarith [this.1, this.2]
  · next e => rw [if_neg e]; exact this

/-- The data of one kind of cell. -/
structure Data (Λ : Type) where
  𝓥 : Finset Λ
  r : ℕ
  ε : ℝ
  A : ℝ

/-- The pieces of one kind: words in the cell 0 with at least one field. The last clause is used only to see that all numbers are finite. -/
def Good (κ : T → Data Λ) (k r₀ : ℕ) (B ℓ : ℝ) (t : Option T) (x : Piece Λ T) : Prop :=
  x.1 = t ∧ match t with
    | none => x.2 = []
    | some t => x.2 ≠ [] ∧ UnitWord (κ t).𝓥 k (κ t).r (κ t).ε (Cell ℓ (κ t).ε 0) x.2 ∧ ∀ p ∈ x.2, ∀ j ≤ r₀, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B

/-- The weight of a piece. -/
def wt (κ : T → Data Λ) (x : Piece Λ T) : ℝ := match x.1 with
  | none => 1
  | some t => (κ t).A ^ x.2.length

theorem list_prod_le {f g : (Λ × Test) → ℝ} : ∀ {w : Word Λ}, (∀ p ∈ w, |f p| ≤ g p) → |(w.map f).prod| ≤ (w.map g).prod := by
  intro w
  induction w with
  | nil => simp
  | cons p w ih =>
    intro h
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) (abs_nonneg _) ((abs_nonneg _).trans (h p List.mem_cons_self))

theorem Good.turn {κ : T → Data Λ} {k r₀ : ℕ} {B ℓ : ℝ} {θ : Fin 4 → Λ → Λ} (hθ : ∀ t μ, ∀ V ∈ (κ t).𝓥, θ μ V ∈ (κ t).𝓥) (μ : Fin 4)
    (t : Option T) (x : Piece Λ T) (h : Good κ k r₀ B ℓ t x) : Good κ k r₀ B ℓ t (turnP θ ℓ μ x) := by
  refine ⟨h.1, ?_⟩
  cases t with
  | none => have : x.2 = [] := h.2; simp [turnP, Cell.turn, reflW, this]
  | some t =>
    obtain ⟨h1, h2, h3⟩ := h.2
    refine ⟨by simpa [turnP, Cell.turn, reflW] using h1, ?_, ?_⟩
    · refine (h2.refl (S' := Cell ℓ (κ t).ε (flipCell μ 0)) (hθ t μ) fun x hx => cell_flip hx).shift _ fun x hx ν => ?_
      have := hx ν
      rw [PiLp.sub_apply, vec_apply] at this
      by_cases e : ν = μ
      · simp only [flipCell, e, if_true, Pi.zero_apply] at this ⊢
        push_cast at this ⊢
        constructor <;> linarith [this.1, this.2]
      · simp only [flipCell, e, if_false, Pi.zero_apply] at this ⊢
        push_cast at this ⊢
        constructor <;> linarith [this.1, this.2]
    · intro p hp j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      exact (shift_norm _ _ _).trans ((mirrorT_norm _ _ _).trans (h3 q hq' j hj))

theorem mem_tile {H : ℕ} {ℓ : ℝ} {a : (Fin 4 → ℤ) → Piece Λ T} {p : (Λ × Test)} (hp : p ∈ tileWord ℓ H a) :
    ∃ n ∈ grid H, ∃ q ∈ (a n).2, p = shiftM (vec ℓ n) q := by
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨n, Finset.mem_toList.1 hn, q, hq, rfl⟩


/-- Placing the pieces in the grid preserves labels and separation. -/
theorem nice_tile {𝓥 : Finset Λ} {k r H : ℕ} {d ε ℓ : ℝ} (hℓ : 0 < ℓ) (hs : d = 2 * H * ℓ) (hε : 0 < ε)
    {a : (Fin 4 → ℤ) → Piece Λ T} (h : ∀ n ∈ grid H, UnitWord 𝓥 k r ε (Cell ℓ ε 0) (a n).2) :
    (∀ p ∈ tileWord ℓ H a, p.1 ∈ 𝓥) ∧ Nice d ε (tileWord ℓ H a) := by
  have h1 : ∀ n ∈ grid H, UnitWord 𝓥 k r ε (Cell ℓ ε n) (place ℓ n (a n).2) := fun n hn =>
    (h n hn).shift _ fun x hx μ => by
      have := hx μ
      rw [PiLp.sub_apply, vec_apply] at this
      simp only [Pi.zero_apply] at this
      push_cast at this
      constructor <;> linarith [this.1, this.2]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
    exact (h1 n (Finset.mem_toList.1 hn)).label p hp
  · intro p hp x hx μ
    obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
    have hn := Finset.mem_toList.1 hn
    have hS := (h1 n hn).supp p hp hx μ
    have h2 := mem_grid.1 hn μ
    have h3 : (-H : ℝ) ≤ n μ := by exact_mod_cast h2.1
    have h4 : (n μ : ℝ) + 1 ≤ H := by exact_mod_cast (by omega : n μ + 1 ≤ H)
    rw [hs, abs_le]
    constructor <;> nlinarith
  · unfold tileWord
    rw [List.pairwise_flatMap]
    refine ⟨fun n hn => (h1 n (Finset.mem_toList.1 hn)).sep, ?_⟩
    refine (Finset.nodup_toList (grid H)).imp_of_mem fun {n n'} hn hn' hne p hp q hq x hx y hy => ?_
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hne
    have hx := (h1 n (Finset.mem_toList.1 hn)).supp p hp hx μ
    have hy := (h1 n' (Finset.mem_toList.1 hn')).supp q hq hy μ
    refine le_trans ?_ (PiLp.norm_apply_le (x - y) μ)
    rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
    rcases lt_or_gt_of_ne hμ with hl | hl
    · right
      have : (n μ : ℝ) + 1 ≤ n' μ := by exact_mod_cast hl
      nlinarith
    · left
      have : (n' μ : ℝ) + 1 ≤ n μ := by exact_mod_cast hl
      nlinarith

/-- A product over the word of a tiling is a product over the cells. -/
theorem prod_tile (ℓ : ℝ) (H : ℕ) (a : (Fin 4 → ℤ) → Piece Λ T) (c : ℝ) :
    ((tileWord ℓ H a).map fun _ => c).prod = ∏ n ∈ grid H, c ^ (a n).2.length := by
  rw [List.map_const', List.prod_replicate, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [tileWord, List.length_flatMap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact Finset.sum_congr rfl fun n _ => by rw [place, List.length_map]

theorem one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

theorem card_grid (H : ℕ) : (grid H).card = (2 * H) ^ 4 := by
  simp [grid, box, Fintype.card_piFinset]
  omega

theorem size_nonneg (r : ℕ) (f : Test) : 0 ≤ size r f := by
  unfold size
  exact apply_nonneg _ _

theorem size_le {r : ℕ} {f : Test} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ B) :
    size r f ≤ B :=
  Seminorm.finset_sup_apply_le hB fun j hj => h j (by simpa using hj)

section
variable {θ : Fin 4 → Λ → Λ} {d : ℝ} {𝓛 : Finset Λ} {l : Word Λ → ℝ} {κ : T → Data Λ} {C : T → ℝ} {K : T → ℕ} {ℓ : ℝ}

/-- Everything that is fixed: the facts at one period and the constants of the kinds. -/
structure Setup (θ : Fin 4 → Λ → Λ) (𝓛 : Finset Λ) (d : ℝ) (H : ℕ) (l : Word Λ → ℝ) (κ : T → Data Λ) (C : T → ℝ) (K : T → ℕ) (ℓ : ℝ) : Prop where
  lim : BoxLaws d θ l
  theta : ∀ t μ, ∀ V ∈ (κ t).𝓥, θ μ V ∈ (κ t).𝓥
  theta_theta : ∀ μ V, θ μ (θ μ V) = V
  sub : ∀ t, (κ t).𝓥 ⊆ 𝓛
  pos : 0 < ℓ
  side : d = 2 * H * ℓ
  hH : 1 ≤ H
  eps : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1
  many : ∀ t, Many d l (κ t).𝓥 (C t) (K t) (κ t).r
  factor : ∀ t, Real.exp (|C t| * ℓ ^ 4) * max 1 (|C t| / (κ t).ε ^ K t) ≤ (κ t).A

namespace Setup
variable {H : ℕ} (b : Setup θ 𝓛 d H l κ C K ℓ)
include b

theorem one_le (t : T) : 1 ≤ (κ t).A :=
  (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg (abs_nonneg _) (pow_nonneg b.pos.le _))) (le_max_left _ _)).trans (b.factor t)

theorem one_le_wt (x : Piece Λ T) : 1 ≤ wt κ x := by
  unfold wt; split
  · exact le_rfl
  · exact one_le_pow₀ (b.one_le _)

/-- One kind in all cells. -/
theorem pure_le {k r₀ : ℕ} {B : ℝ} {a : (Fin 4 → ℤ) → Piece Λ T} (t : Option T) (ha : ∀ n, Good κ k r₀ B ℓ t (a n)) :
    l (tileWord ℓ H a) ≤ ∏ n ∈ grid H, wt κ (a n) := by
  cases t with
  | none =>
    have e : tileWord ℓ H a = [] := by
      refine List.flatMap_eq_nil_iff.2 fun n _ => ?_
      have : (a n).2 = [] := (ha n).2
      simp [place, this]
    rw [e]
    exact b.lim.nil.trans (one_le_prod_real fun n => b.one_le_wt _)
  | some t =>
    have hw := nice_tile (T := T) (a := a) (d := d) b.pos b.side (b.eps t).1 fun n _ => (ha n).2.2.1
    refine (b.many t _ _ (b.eps t).1 (b.eps t).2 hw.1 hw.2).trans ?_
    have h1 : ((tileWord ℓ H a).map fun p => C t / (κ t).ε ^ K t * size (κ t).r p.2).prod ≤
        ((tileWord ℓ H a).map fun _ => max 1 (|C t| / (κ t).ε ^ K t)).prod := by
      refine (le_abs_self _).trans (list_prod_le fun p hp => ?_)
      obtain ⟨n, _, q, hq, rfl⟩ := mem_tile hp
      rw [abs_mul, abs_div, abs_of_pos (pow_pos (b.eps t).1 _), abs_of_nonneg (size_nonneg _ _)]
      have h2 : size (κ t).r (shiftM (vec ℓ n) q).2 ≤ 1 :=
        size_le zero_le_one fun j hj => (shift_norm _ _ _).trans ((ha n).2.2.1.norm q hq j hj)
      have h3 : 0 ≤ |C t| / (κ t).ε ^ K t := div_nonneg (abs_nonneg _) (pow_pos (b.eps t).1 _).le
      exact (mul_le_of_le_one_right h3 h2).trans (le_max_right _ _)
    rw [prod_tile] at h1
    have h2 : Real.exp (C t * d ^ 4) ≤ ∏ _n ∈ grid H, Real.exp (|C t| * ℓ ^ 4) := by
      rw [Finset.prod_const, card_grid, ← Real.exp_nat_mul, b.side]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (C t)) (show (0 : ℝ) ≤ (2 * H * ℓ) ^ 4 by have := b.pos; positivity)]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ((mul_le_mul_of_nonneg_right h2 ?_).trans ?_)
    · exact Finset.prod_nonneg fun n _ => pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun n _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)) fun n _ => ?_
      have e : wt κ (a n) = (κ t).A ^ (a n).2.length := by unfold wt; rw [(ha n).1]
      rw [e]
      have hn : (a n).2.length ≠ 0 := by simpa using (ha n).2.1
      refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))) (b.factor t) _)
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      exact le_self_pow₀ (Real.one_le_exp (mul_nonneg (abs_nonneg _) (pow_nonneg b.pos.le _))) hn

theorem unit {k r₀ : ℕ} {B e : ℝ} (he : ∀ t, e ≤ (κ t).ε) {t : Option T} {x : Piece Λ T} (h : Good κ k r₀ B ℓ t x) :
    UnitWord 𝓛 k 0 e (Cell ℓ e 0) x.2 := by
  cases t with
  | none => have : x.2 = [] := h.2; rw [this]; exact UnitWord.nil
  | some t =>
    have := h.2.2.1.weaken (S' := Cell ℓ e 0) (Nat.zero_le _) (he t) fun x hx μ => by
      have := hx μ; constructor <;> linarith [this.1, this.2, he t]
    exact { this with label := fun p hp => b.sub t (this.label p hp) }

end Setup

end

end Cell
end
end TargetReconstruction.Periodic
