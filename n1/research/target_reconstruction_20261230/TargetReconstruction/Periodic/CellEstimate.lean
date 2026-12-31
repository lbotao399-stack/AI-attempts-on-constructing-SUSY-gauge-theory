import TargetReconstruction.Periodic.CellBounds

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Cell
open Function

variable {Λ : Type} {T : Type}
variable {θ : Fin 4 → Λ → Λ} {d : ℝ} {𝓛 : Finset Λ} {l : Word Λ → ℝ} {κ : T → Data Λ} {C : T → ℝ} {K : T → ℕ} {ℓ : ℝ}
theorem nice_perm {δ : ℝ} {w w' : Word Λ} (h : Nice d δ w) (hp : w.Perm w') : Nice d δ w' :=
  ⟨fun p hq => h.inside p (hp.mem_iff.2 hq), (hp.pairwise_iff fun h => Sep.symm h).1 h.sep⟩

theorem nice_sublist {δ : ℝ} {w w' : Word Λ} (h : Nice d δ w) (hs : w'.Sublist w) : Nice d δ w' :=
  ⟨fun p hq => h.inside p (hs.subset hq), h.sep.sublist hs⟩

theorem wt_turn (κ : T → Data Λ) (θ : Fin 4 → Λ → Λ) (ℓ : ℝ) (μ : Fin 4) (x : Piece Λ T) : wt κ (turnP θ ℓ μ x) = wt κ x := by
  unfold wt turnP turn reflW
  simp only [List.length_map]

/-- **Chessboard estimate for all tilings.** -/
theorem Setup.tile_le {H : ℕ} (b : Setup θ 𝓛 d H l κ C K ℓ) [Finite T] {k r₀ K₀ : ℕ} {B C₀ : ℝ} (hM : Many d l 𝓛 C₀ K₀ r₀)
    {a : (Fin 4 → ℤ) → Piece Λ T} (ha : Tiling H (Good κ k r₀ B ℓ) a) : l (tileWord ℓ H a) ≤ ∏ n ∈ grid H, wt κ (a n) := by
  obtain ⟨e, he, he'⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ (κ t).ε := by
    rcases isEmpty_or_nonempty T with h | h
    · exact ⟨1, one_pos, fun t => (h.false t).elim⟩
    · obtain ⟨t, ht⟩ := Finite.exists_min fun t => (κ t).ε
      exact ⟨_, (b.eps t).1, ht⟩
  let e' := min e 1
  have he0 : 0 < e' := lt_min he one_pos
  have hee : ∀ t, e' ≤ (κ t).ε := fun t => (min_le_left _ _).trans (he' t)
  have P1 : ∀ a : (Fin 4 → ℤ) → Piece Λ T, 1 ≤ ∏ n ∈ grid H, wt κ (a n) := fun a => one_le_prod_real fun n => b.one_le_wt _
  have P0 : ∀ a : (Fin 4 → ℤ) → Piece Λ T, 0 < ∏ n ∈ grid H, wt κ (a n) := fun a => one_pos.trans_le (P1 a)
  have un : ∀ {a}, Tiling H (Good κ k r₀ B ℓ) a → ∀ n, UnitWord 𝓛 k 0 e' (Cell ℓ e' 0) (a n).2 := fun ha n => by
    obtain ⟨t, ht⟩ := ha.kind n; exact b.unit hee ht
  have regular : ∀ {a}, Tiling H (Good κ k r₀ B ℓ) a →
      (∀ p ∈ tileWord ℓ H a, p.1 ∈ 𝓛) ∧ Nice d e' (tileWord ℓ H a) :=
    fun {a} ha => nice_tile (a := a) b.pos b.side he0 fun n _ => un ha n
  have nice : ∀ {a}, Tiling H (Good κ k r₀ B ℓ) a → Nice d e' (tileWord ℓ H a) :=
    fun ha => (regular ha).2
  have hρ := Good.turn (k := k) (r₀ := r₀) (B := B) (ℓ := ℓ) b.theta
  let M := max 1 (|C₀| / e' ^ K₀ * max B 0)
  have key := tiling_le_one (F := fun a => l (tileWord ℓ H a) / ∏ n ∈ grid H, wt κ (a n)) (B := Real.exp (C₀ * d ^ 4) * ∏ _n ∈ grid H, M ^ k)
    b.hH hρ (fun a _ => div_nonneg (b.lim.nonneg _) (P0 a).le) ?_ ?_ ?_ ?_ ha
  · exact (div_le_one (P0 a)).1 key
  · intro a ha
    refine (div_le_self (b.lim.nonneg _) (P1 a)).trans ((hM e' _ he0 (min_le_right _ _) (regular ha).1 (nice ha)).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    refine (le_abs_self _).trans ((list_prod_le (g := fun _ => M) fun p hp => ?_).trans ?_)
    · obtain ⟨n, _, q, hq, rfl⟩ := mem_tile hp
      obtain ⟨t, ht⟩ := ha.kind n
      have hs : size r₀ (shiftM (vec ℓ n) q).2 ≤ max B 0 := by
        refine size_le (le_max_right _ _) fun j hj => (shift_norm _ _ _).trans ((?_ : _ ≤ B).trans (le_max_left _ _))
        cases t with
        | none => have : (a n).2 = [] := ht.2; rw [this] at hq; simp at hq
        | some t => exact ht.2.2.2 q hq j hj
      rw [abs_mul, abs_div, abs_of_pos (pow_pos he0 _), abs_of_nonneg (size_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) (pow_pos he0 _).le)).trans (le_max_right _ _)
    · rw [prod_tile]
      exact Finset.prod_le_prod (fun n _ => pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) fun n _ => pow_le_pow_right₀ (le_max_left _ _) (un ha n).len
  · intro a ha q
    obtain ⟨w, h1, h2⟩ := tileWord_shift b.hH b.side ha.per q
    have n2 := nice_perm (nice (ha.shift q)) h2.symm
    have e1 : l (tileWord ℓ H fun n => a (n + q)) = l (tileWord ℓ H a) :=
      (b.lim.perm e' _ _ he0 n2 h2).trans (b.lim.wrap e' _ _ w he0 (nice ha) n2 h1)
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
    have n0 := nice_perm (nice ha) (tileWord_split ℓ H μ a)
    have n2 := nice_perm (nice hdn) (tileWord_dn θ ℓ H μ a)
    have hU : Nice d e' (upper ℓ H μ a) := nice_sublist n0 (List.sublist_append_right _ _)
    have hu : Nice d e' (reflW θ μ (lower ℓ H μ a)) := nice_sublist n2 (List.sublist_append_right _ _)
    have hrr : reflW θ μ (reflW θ μ (lower ℓ H μ a)) = lower ℓ H μ a :=
      reflW_reflW fun p _ => b.theta_theta μ _
    have hcell : ∀ n, ∀ p ∈ place ℓ n (a n).2, ∀ x ∈ tsupport p.2, ℓ * n μ + e' ≤ x μ ∧ x μ ≤ ℓ * (n μ + 1) - e' := by
      intro n p hp x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := (un ha n).supp q hq (shift_supp hx) μ
      rw [PiLp.sub_apply, vec_apply] at this
      simp only [Pi.zero_apply] at this; push_cast at this
      constructor <;> linarith [this.1, this.2]
    have mU : ∀ p ∈ upper ℓ H μ a, ∀ x ∈ tsupport p.2, e' ≤ x μ := by
      intro p hp x hx
      obtain ⟨n, hn, hp⟩ := List.mem_flatMap.1 hp
      have h1 := (hcell n p hp x hx).1
      have h2 : (0 : ℝ) ≤ n μ := by exact_mod_cast (Finset.mem_filter.1 (Finset.mem_toList.1 hn)).2
      linarith [mul_nonneg b.pos.le h2]
    have mu : ∀ p ∈ reflW θ μ (lower ℓ H μ a), ∀ x ∈ tsupport p.2, e' ≤ x μ := by
      intro p hp x hx
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨n, hn, hp'⟩ := List.mem_flatMap.1 hp'
      have h1 := (hcell n p hp' _ (mirrorT_supp hx)).2
      rw [mirror_apply, if_pos rfl] at h1
      have h2 : (n μ : ℝ) + 1 ≤ 0 := by exact_mod_cast (show n μ + 1 ≤ 0 by have := (Finset.mem_filter.1 (Finset.mem_toList.1 hn)).2; omega)
      linarith [mul_nonneg b.pos.le (sub_nonneg.2 h2)]
    have h := b.lim.refl e' μ _ _ _ _ he0 hu hU mu mU (mirrorOf_list θ μ _) (mirrorOf_list θ μ _)
    rw [hrr, b.lim.perm e' _ _ he0 (nice ha) (tileWord_split ℓ H μ a), b.lim.perm e' _ _ he0 (nice hup) (tileWord_up θ ℓ H μ a),
      b.lim.perm e' _ _ he0 (nice hdn) (tileWord_dn θ ℓ H μ a)] at h
    have split : ∀ g : (Fin 4 → ℤ) → ℝ, ∏ n ∈ grid H, g n = (∏ n ∈ above H μ, g n) * ∏ n ∈ below H μ, g n := fun g =>
      (Finset.prod_filter_mul_prod_filter_not (grid H) (fun n => 0 ≤ n μ) g).symm
    have w1 : ∏ n ∈ below H μ, wt κ (up H (turnP θ ℓ) μ a n) = ∏ n ∈ above H μ, wt κ (a n) :=
      (Finset.prod_congr rfl fun n hn => by rw [up_below hn, wt_turn]; rfl).trans (sum_below (M := Additive ℝ) H μ fun n => Additive.ofMul (wt κ (a n)))
    have w2 : ∏ n ∈ above H μ, wt κ (dn H (turnP θ ℓ) μ a n) = ∏ n ∈ below H μ, wt κ (a n) :=
      (Finset.prod_congr rfl fun n hn => by rw [dn_above hn, wt_turn]; rfl).trans (sum_above (M := Additive ℝ) H μ fun n => Additive.ofMul (wt κ (a n)))
    have w3 : ∏ n ∈ above H μ, wt κ (up H (turnP θ ℓ) μ a n) = ∏ n ∈ above H μ, wt κ (a n) :=
      Finset.prod_congr rfl fun n hn => by rw [up_above hn]
    have w4 : ∏ n ∈ below H μ, wt κ (dn H (turnP θ ℓ) μ a n) = ∏ n ∈ below H μ, wt κ (a n) :=
      Finset.prod_congr rfl fun n hn => by rw [dn_below hn]
    beta_reduce
    rw [div_pow, div_mul_div_comm]
    have e : (∏ n ∈ grid H, wt κ (up H (turnP θ ℓ) μ a n)) * ∏ n ∈ grid H, wt κ (dn H (turnP θ ℓ) μ a n) = (∏ n ∈ grid H, wt κ (a n)) ^ 2 := by
      rw [split, split (fun n => wt κ (dn H (turnP θ ℓ) μ a n)), split (fun n => wt κ (a n)), w1, w2, w3, w4]; ring
    rw [e]
    rw [mul_comm (l _)]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · rintro a - ⟨t, ht⟩
    exact (div_le_one (P0 a)).2 (b.pure_le t ht)

end Cell
end
end TargetReconstruction.Periodic
