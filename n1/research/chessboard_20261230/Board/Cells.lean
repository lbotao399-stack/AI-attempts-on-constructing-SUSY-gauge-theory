import Board.Pieces

/-!
# Different contents in many cells of one torus

Each kind `t` of cell has a finite set of labels, a distance `ε`, and a factor `A` for each field. The value of a word is at most the product of
the factors `A` of its fields (`word_le`). The factor of a field depends on its own cell only, not on the contents of the other cells. This is
Lemma 1 (17) of the note *Operators* at one period.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes

noncomputable section
namespace Board

variable {tr : Trajectory} {T : Type}

/-- The data of one kind of cell. -/
structure Kind where
  𝓥 : Finset Label
  r : ℕ
  ε : ℝ
  A : ℝ

/-- The pieces of one kind: words in the cell 0 with at least one field. The last clause is used only to see that all numbers are finite. -/
def Good (κ : T → Kind) (k r₀ : ℕ) (B ℓ : ℝ) (t : Option T) (x : Piece T) : Prop :=
  x.1 = t ∧ match t with
    | none => x.2 = []
    | some t => x.2 ≠ [] ∧ UnitWord (κ t).𝓥 k (κ t).r (κ t).ε (cell ℓ (κ t).ε 0) x.2 ∧ ∀ p ∈ x.2, ∀ j ≤ r₀, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B

/-- The weight of a piece. -/
def wt (κ : T → Kind) (x : Piece T) : ℝ := match x.1 with
  | none => 1
  | some t => (κ t).A ^ x.2.length

theorem list_prod_le {f g : Mark → ℝ} : ∀ {w : Word}, (∀ p ∈ w, |f p| ≤ g p) → |(w.map f).prod| ≤ (w.map g).prod := by
  intro w
  induction w with
  | nil => simp
  | cons p w ih =>
    intro h
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) (abs_nonneg _) ((abs_nonneg _).trans (h p List.mem_cons_self))

theorem Good.turn {κ : T → Kind} {k r₀ : ℕ} {B ℓ : ℝ} {θ : Fin 4 → Label → Label} (hθ : ∀ t μ, ∀ V ∈ (κ t).𝓥, θ μ V ∈ (κ t).𝓥) (μ : Fin 4)
    (t : Option T) (x : Piece T) (h : Good κ k r₀ B ℓ t x) : Good κ k r₀ B ℓ t (turnP θ ℓ μ x) := by
  refine ⟨h.1, ?_⟩
  cases t with
  | none => have : x.2 = [] := h.2; simp [turnP, Board.turn, reflW, this]
  | some t =>
    obtain ⟨h1, h2, h3⟩ := h.2
    refine ⟨by simpa [turnP, Board.turn, reflW] using h1, ?_, ?_⟩
    · refine (h2.refl (S' := cell ℓ (κ t).ε (flipCell μ 0)) (hθ t μ) fun x hx => cell_flip hx).shift _ fun x hx ν => ?_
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
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
      exact (shiftT_norm _ _ _).trans ((reflT_norm _ _ _).trans (h3 q hq' j hj))

theorem filled_tile {𝓥 : Finset Label} {k r H : ℕ} {ε ℓ : ℝ} {a : (Fin 4 → ℤ) → Piece T}
    (h : ∀ n ∈ grid H, UnitWord 𝓥 k r ε (cell ℓ ε 0) (a n).2) : Filled 𝓥 k r ε ℓ ε (grid H) (tileWord ℓ H a) :=
  ⟨fun n => place ℓ n (a n).2, fun n hn => (h n hn).shift _ fun x hx μ => by
    have := hx μ
    rw [PiLp.sub_apply, vec_apply] at this
    simp only [Pi.zero_apply] at this; push_cast at this
    constructor <;> linarith [this.1, this.2], coe_flatMap _ _⟩

theorem nice_tile {𝓥 : Finset Label} {i k r H : ℕ} {ε ℓ : ℝ} (hℓ : 0 < ℓ) (hs : tr.side i = 2 * H * ℓ) (hε : 0 < ε) {a : (Fin 4 → ℤ) → Piece T}
    (h : ∀ n ∈ grid H, UnitWord 𝓥 k r ε (cell ℓ ε 0) (a n).2) : Nice tr 𝓥 i ε (tileWord ℓ H a) where
  lab p hp := by obtain ⟨_, _, h, _⟩ := (filled_tile h).mem hp; exact h
  ins := inside hℓ.le hs subset_rfl (filled_tile h)
  sep := (filled_tile h).sep hℓ.le hε

theorem mem_tile {H : ℕ} {ℓ : ℝ} {a : (Fin 4 → ℤ) → Piece T} {p : Mark} (hp : p ∈ tileWord ℓ H a) :
    ∃ n ∈ grid H, ∃ q ∈ (a n).2, p = shiftM (vec ℓ n) q := by
  obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨n, Finset.mem_toList.1 hn, q, hq, rfl⟩

/-- A product over the word of a tiling is a product over the cells. -/
theorem prod_tile (ℓ : ℝ) (H : ℕ) (a : (Fin 4 → ℤ) → Piece T) (c : ℝ) :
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

theorem sup_le_one {r : ℕ} {f : Test} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j f ≤ B) :
    (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) f ≤ B :=
  Seminorm.finset_sup_apply_le hB fun j hj => h j (by simpa [Nat.lt_succ_iff] using hj)

section
variable {D : Notes tr} {𝓛 : Finset Label} {i : ℕ} {l : Word → ℝ} {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {ℓ : ℝ}

/-- Everything that is fixed: the facts at one period and the constants of the kinds. -/
structure Setup (D : Notes tr) (𝓛 : Finset Label) (i H : ℕ) (l : Word → ℝ) (κ : T → Kind) (C : T → ℝ) (K : T → ℕ) (ℓ : ℝ) : Prop where
  lim : Limits D 𝓛 i l
  theta : ∀ t μ, ∀ V ∈ (κ t).𝓥, D.θ μ V ∈ (κ t).𝓥
  theta_theta : ∀ μ, ∀ V ∈ 𝓛, D.θ μ (D.θ μ V) = V
  sub : ∀ t, (κ t).𝓥 ⊆ 𝓛
  pos : 0 < ℓ
  cells : ∃ m : ℕ, ℓ = 2 * m * D.a₀
  side : tr.side i = 2 * H * ℓ
  hH : 1 ≤ H
  eps : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1
  many : ∀ t, Many tr (κ t).𝓥 (C t) (K t) (κ t).r i l
  factor : ∀ t, Real.exp (|C t| * ℓ ^ 4) * max 1 (|C t| / (κ t).ε ^ K t) ≤ (κ t).A

namespace Setup
variable {H : ℕ} (b : Setup D 𝓛 i H l κ C K ℓ)
include b

theorem one_le (t : T) : 1 ≤ (κ t).A :=
  (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg (abs_nonneg _) (pow_nonneg b.pos.le _))) (le_max_left _ _)).trans (b.factor t)

theorem one_le_wt (x : Piece T) : 1 ≤ wt κ x := by
  unfold wt; split
  · exact le_rfl
  · exact one_le_pow₀ (b.one_le _)

/-- One kind in all cells. -/
theorem pure_le {k r₀ : ℕ} {B : ℝ} {a : (Fin 4 → ℤ) → Piece T} (t : Option T) (ha : ∀ n, Good κ k r₀ B ℓ t (a n)) :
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
    have hw := nice_tile (T := T) (tr := tr) b.pos b.side (b.eps t).1 fun n _ => (ha n).2.2.1
    refine (b.many t _ _ (b.eps t).1 (b.eps t).2 hw).trans ?_
    have h1 : ((tileWord ℓ H a).map fun p => C t / (κ t).ε ^ K t * (Finset.range ((κ t).r + 1)).sup (SchwartzMap.seminorm ℂ 0) p.2).prod ≤
        ((tileWord ℓ H a).map fun _ => max 1 (|C t| / (κ t).ε ^ K t)).prod := by
      refine (le_abs_self _).trans (list_prod_le fun p hp => ?_)
      obtain ⟨n, _, q, hq, rfl⟩ := mem_tile hp
      rw [abs_mul, abs_div, abs_of_pos (pow_pos (b.eps t).1 _), abs_of_nonneg (apply_nonneg _ _)]
      have h2 : (Finset.range ((κ t).r + 1)).sup (SchwartzMap.seminorm ℂ 0) (shiftM (vec ℓ n) q).2 ≤ 1 :=
        sup_le_one zero_le_one fun j hj => (shiftT_norm _ _ _).trans ((ha n).2.2.1.norm q hq j hj)
      have h3 : 0 ≤ |C t| / (κ t).ε ^ K t := div_nonneg (abs_nonneg _) (pow_pos (b.eps t).1 _).le
      exact (mul_le_of_le_one_right h3 h2).trans (le_max_right _ _)
    rw [prod_tile] at h1
    have h2 : Real.exp (C t * tr.side i ^ 4) ≤ ∏ _n ∈ grid H, Real.exp (|C t| * ℓ ^ 4) := by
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

theorem unit {k r₀ : ℕ} {B e : ℝ} (he : ∀ t, e ≤ (κ t).ε) {t : Option T} {x : Piece T} (h : Good κ k r₀ B ℓ t x) :
    UnitWord 𝓛 k 0 e (cell ℓ e 0) x.2 := by
  cases t with
  | none => have : x.2 = [] := h.2; rw [this]; exact UnitWord.nil
  | some t =>
    have := h.2.2.1.weaken (S' := cell ℓ e 0) (Nat.zero_le _) (he t) fun x hx μ => by
      have := hx μ; constructor <;> linarith [this.1, this.2, he t]
    exact { this with label := fun p hp => b.sub t (this.label p hp) }

end Setup

theorem Nice.perm {i : ℕ} {δ : ℝ} {w w' : Word} (h : Nice tr 𝓛 i δ w) (hp : w.Perm w') : Nice tr 𝓛 i δ w' :=
  ⟨fun p hq => h.lab p (hp.mem_iff.2 hq), fun p hq => h.ins p (hp.mem_iff.2 hq), (hp.pairwise_iff fun h => Sep.symm h).1 h.sep⟩

theorem Nice.sublist {i : ℕ} {δ : ℝ} {w w' : Word} (h : Nice tr 𝓛 i δ w) (hs : w'.Sublist w) : Nice tr 𝓛 i δ w' :=
  ⟨fun p hq => h.lab p (hs.subset hq), fun p hq => h.ins p (hs.subset hq), h.sep.sublist hs⟩

theorem wt_turn (κ : T → Kind) (θ : Fin 4 → Label → Label) (ℓ : ℝ) (μ : Fin 4) (x : Piece T) : wt κ (turnP θ ℓ μ x) = wt κ x := by
  unfold wt turnP turn reflW
  simp only [List.length_map, List.length_reverse]

/-- **Chessboard estimate for all tilings.** -/
theorem Setup.tile_le {H : ℕ} (b : Setup D 𝓛 i H l κ C K ℓ) [Finite T] {k r₀ K₀ : ℕ} {B C₀ : ℝ} (hM : Many tr 𝓛 C₀ K₀ r₀ i l)
    {a : (Fin 4 → ℤ) → Piece T} (ha : Tiling H (Good κ k r₀ B ℓ) a) : l (tileWord ℓ H a) ≤ ∏ n ∈ grid H, wt κ (a n) := by
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ (κ t).ε := by
    rcases isEmpty_or_nonempty T with h | h
    · exact ⟨1, one_pos, fun t => (h.false t).elim⟩
    · obtain ⟨t, ht⟩ := Finite.exists_min fun t => (κ t).ε
      exact ⟨_, (b.eps t).1, ht⟩
  let e' := min e 1
  have he0 : 0 < e' := lt_min he one_pos
  have hee : ∀ t, e' ≤ (κ t).ε := fun t => (min_le_left _ _).trans (he' t)
  have P1 : ∀ a : (Fin 4 → ℤ) → Piece T, 1 ≤ ∏ n ∈ grid H, wt κ (a n) := fun a => one_le_prod_real fun n => b.one_le_wt _
  have P0 : ∀ a : (Fin 4 → ℤ) → Piece T, 0 < ∏ n ∈ grid H, wt κ (a n) := fun a => one_pos.trans_le (P1 a)
  have un : ∀ {a}, Tiling H (Good κ k r₀ B ℓ) a → ∀ n, UnitWord 𝓛 k 0 e' (cell ℓ e' 0) (a n).2 := fun ha n => by
    obtain ⟨t, ht⟩ := ha.kind n; exact b.unit hee ht
  have nice : ∀ {a}, Tiling H (Good κ k r₀ B ℓ) a → Nice tr 𝓛 i e' (tileWord ℓ H a) := fun ha => nice_tile b.pos b.side he0 fun n _ => un ha n
  have hρ := Good.turn (k := k) (r₀ := r₀) (B := B) (ℓ := ℓ) b.theta
  let M := max 1 (|C₀| / e' ^ K₀ * max B 0)
  have key := tiling_le_one (F := fun a => l (tileWord ℓ H a) / ∏ n ∈ grid H, wt κ (a n)) (B := Real.exp (C₀ * tr.side i ^ 4) * ∏ _n ∈ grid H, M ^ k)
    b.hH hρ (fun a _ => div_nonneg (b.lim.nonneg _) (P0 a).le) ?_ ?_ ?_ ?_ ha
  · exact (div_le_one (P0 a)).1 key
  · intro a ha
    refine (div_le_self (b.lim.nonneg _) (P1 a)).trans ((hM e' _ he0 (min_le_right _ _) (nice ha)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    refine (le_abs_self _).trans ((list_prod_le (g := fun _ => M) fun p hp => ?_).trans ?_)
    · obtain ⟨n, _, q, hq, rfl⟩ := mem_tile hp
      obtain ⟨t, ht⟩ := ha.kind n
      have hs : (Finset.range (r₀ + 1)).sup (SchwartzMap.seminorm ℂ 0) (shiftM (vec ℓ n) q).2 ≤ max B 0 := by
        refine sup_le_one (le_max_right _ _) fun j hj => (shiftT_norm _ _ _).trans ((?_ : _ ≤ B).trans (le_max_left _ _))
        cases t with
        | none => have : (a n).2 = [] := ht.2; rw [this] at hq; simp at hq
        | some t => exact ht.2.2.2 q hq j hj
      rw [abs_mul, abs_div, abs_of_pos (pow_pos he0 _), abs_of_nonneg (apply_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) (pow_pos he0 _).le)).trans (le_max_right _ _)
    · rw [prod_tile]
      exact Finset.prod_le_prod (fun n _ => pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) fun n _ => pow_le_pow_right₀ (le_max_left _ _) (un ha n).len
  · intro a ha q
    obtain ⟨m, hm⟩ := b.cells
    have hs := b.side
    rw [hm] at hs
    obtain ⟨q', w, h1, h2⟩ := tileWord_shift D b.hH hs ha.per q
    rw [← hm] at h1 h2
    have n1 := nice ha
    rw [← h1] at n1
    have n2 := (nice (ha.shift q)).perm h2.symm
    have e1 : l (tileWord ℓ H fun n => a (n + q)) = l (tileWord ℓ H a) := by
      rw [← h1, ← b.lim.wrap e' q' w he0 n1 n2]
      exact (b.lim.perm e' _ _ he0 n2 h2).symm
    have e2 : ∏ n ∈ grid H, wt κ (a (n + q)) = ∏ n ∈ grid H, wt κ (a n) := by
      have := sum_rep (M := Additive ℝ) b.hH q fun n => Additive.ofMul (wt κ (a n))
      refine Eq.trans (Finset.prod_congr rfl fun n _ => ?_) this
      show wt κ (a (n + q)) = wt κ (a (rep H (n + q)))
      rw [rep_eq, ha.per]
    beta_reduce
    rw [e1, e2]
  · intro a ha μ
    have hup := ha.up hρ μ
    have hdn := ha.dn hρ μ
    have n0 := (nice ha).perm (tileWord_split ℓ H μ a)
    have n1 := (nice hup).perm (tileWord_up D.θ ℓ H μ a)
    have n2 := (nice hdn).perm (tileWord_dn D.θ ℓ H μ a)
    have hU : Nice tr 𝓛 i e' (upper ℓ H μ a) := n0.sublist (List.sublist_append_right _ _)
    have hu : Nice tr 𝓛 i e' (reflW D.θ μ (lower ℓ H μ a)) := n2.sublist (List.sublist_append_right _ _)
    have hrr : reflW D.θ μ (reflW D.θ μ (lower ℓ H μ a)) = lower ℓ H μ a :=
      reflW_reflW fun p hp => b.theta_theta μ _ (n0.lab p (List.mem_append_left _ hp))
    have hcell : ∀ n, ∀ p ∈ place ℓ n (a n).2, ∀ x ∈ tsupport p.2, ℓ * n μ + e' ≤ x μ ∧ x μ ≤ ℓ * (n μ + 1) - e' := by
      intro n p hp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := (un ha n).supp q hq (shiftT_supp hx) μ
      rw [PiLp.sub_apply, vec_apply] at this
      simp only [Pi.zero_apply] at this; push_cast at this
      constructor <;> linarith [this.1, this.2]
    have mU : ∀ p ∈ upper ℓ H μ a, ∀ x ∈ tsupport p.2, e' ≤ x μ := by
      intro p hp x hx
      obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
      have h1 := (hcell n p hp x hx).1
      have h2 : (0 : ℝ) ≤ n μ := by exact_mod_cast (Finset.mem_filter.1 (Finset.mem_toList.1 hn)).2
      linarith [mul_nonneg b.pos.le h2]
    have mu : ∀ p ∈ reflW D.θ μ (lower ℓ H μ a), ∀ x ∈ tsupport p.2, e' ≤ x μ := by
      intro p hp x hx
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      obtain ⟨n, hn, hp'⟩ := List.mem_flatMap.1 hp'
      have h1 := (hcell n p hp' _ (reflT_supp hx)).2
      rw [flip_apply, if_pos rfl] at h1
      have h2 : (n μ : ℝ) + 1 ≤ 0 := by exact_mod_cast (show n μ + 1 ≤ 0 by have := (Finset.mem_filter.1 (Finset.mem_toList.1 hn)).2; omega)
      linarith [mul_nonneg b.pos.le (sub_nonneg.2 h2)]
    have h := b.lim.refl e' μ _ _ he0 hu hU mu mU
    rw [hrr, ← b.lim.perm e' _ _ he0 (nice ha) (tileWord_split ℓ H μ a), ← b.lim.perm e' _ _ he0 (nice hup) (tileWord_up D.θ ℓ H μ a),
      ← b.lim.perm e' _ _ he0 (nice hdn) (tileWord_dn D.θ ℓ H μ a)] at h
    have split : ∀ g : (Fin 4 → ℤ) → ℝ, ∏ n ∈ grid H, g n = (∏ n ∈ above H μ, g n) * ∏ n ∈ below H μ, g n := fun g =>
      (Finset.prod_filter_mul_prod_filter_not (grid H) (fun n => 0 ≤ n μ) g).symm
    have w1 : ∏ n ∈ below H μ, wt κ (up H (turnP D.θ ℓ) μ a n) = ∏ n ∈ above H μ, wt κ (a n) :=
      (Finset.prod_congr rfl fun n hn => by rw [up_below hn, wt_turn]; rfl).trans (sum_below (M := Additive ℝ) H μ fun n => Additive.ofMul (wt κ (a n)))
    have w2 : ∏ n ∈ above H μ, wt κ (dn H (turnP D.θ ℓ) μ a n) = ∏ n ∈ below H μ, wt κ (a n) :=
      (Finset.prod_congr rfl fun n hn => by rw [dn_above hn, wt_turn]; rfl).trans (sum_above (M := Additive ℝ) H μ fun n => Additive.ofMul (wt κ (a n)))
    have w3 : ∏ n ∈ above H μ, wt κ (up H (turnP D.θ ℓ) μ a n) = ∏ n ∈ above H μ, wt κ (a n) :=
      Finset.prod_congr rfl fun n hn => by rw [up_above hn]
    have w4 : ∏ n ∈ below H μ, wt κ (dn H (turnP D.θ ℓ) μ a n) = ∏ n ∈ below H μ, wt κ (a n) :=
      Finset.prod_congr rfl fun n hn => by rw [dn_below hn]
    beta_reduce
    rw [div_pow, div_mul_div_comm]
    have e : (∏ n ∈ grid H, wt κ (up H (turnP D.θ ℓ) μ a n)) * ∏ n ∈ grid H, wt κ (dn H (turnP D.θ ℓ) μ a n) = (∏ n ∈ grid H, wt κ (a n)) ^ 2 := by
      rw [split, split (fun n => wt κ (dn H (turnP D.θ ℓ) μ a n)), split (fun n => wt κ (a n)), w1, w2, w3, w4]; ring
    rw [e]
    rw [mul_comm (l _)]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · rintro a - ⟨t, ht⟩
    exact (div_le_one (P0 a)).2 (b.pure_le t ht)

end
end Board
