import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite grid with an explicit collar. No infinite locally finite
sum is interchanged with an unbounded field. -/
noncomputable section
namespace ChargeLimit
abbrev Spatial := Fin 3 → ℝ
namespace Grid
abbrev Index := Fin 3 → ℕ

def box (N : ℕ) : Finset Index :=
  Fintype.piFinset fun _ => Finset.range (2*N+1)

def center (N : ℕ) (i : Index) : Spatial := fun k => (i k : ℝ) - N

lemma center_le {N : ℕ} {i : Index} (hi : i ∈ box N) : ‖center N i‖ ≤ (N:ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
  intro k
  have hk : i k < 2*N+1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hi k)
  have he : (i k:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast Nat.le_of_lt_succ hk
  rw [Real.norm_eq_abs,abs_le]
  simp only [center]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (i k)]

lemma box_card (N : ℕ) : (box N).card = (2*N+1)^3 := by simp [box]

lemma box_cost (B n : ℕ) :
    ((box (B*(n+1))).card:ℝ) ≤ (2*(B:ℝ)+1)^3 * ((n:ℝ)+1)^3 := by
  rw [box_card,← mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

def Near (d N : ℕ) (i j : Index) : Prop := ‖center N i - center N j‖ ≤ (d:ℝ)

def offsets (d : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(d:ℤ)) d

/-- Number of interacting neighbours is independent of the cutoff size. -/
theorem neighbours (d N : ℕ) (i : Index) :
    ∃ t : Finset Index, t.card ≤ (offsets d).card ∧ ∀ j, Near d N i j → j ∈ t := by
  let pos (k : Fin 3 → ℤ) : Index := fun a => ((i a:ℤ) - k a).toNat
  refine ⟨(offsets d).image pos,Finset.card_image_le,?_⟩
  intro j hj
  refine Finset.mem_image.mpr ⟨fun a => (i a:ℤ) - j a,?_,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro a
    rw [Finset.mem_Icc]
    have h := (norm_le_pi_norm (center N i - center N j) a).trans hj
    simp only [Pi.sub_apply,center,Real.norm_eq_abs,sub_sub_sub_cancel_right,abs_le] at h
    exact_mod_cast h
  · ext a
    simp [pos]

def window (χ : ℝ → ℝ) (x : ℝ) : ℝ := χ x - χ (x-1)

lemma partition_coord {χ : ℝ → ℝ} (h0 : ∀ x ≤ 0, χ x = 0) (h1 : ∀ x ≥ 1, χ x = 1)
    (N : ℕ) (x : ℝ) (h : |x| ≤ (N:ℝ) - 1) :
    ∑ i ∈ Finset.range (2*N+1), window χ (x - ((i:ℝ) - N)) = 1 := by
  let f (i : ℕ) := χ (x - ((i:ℝ) - N))
  have he (i : ℕ) : window χ (x - ((i:ℝ) - N)) = f i - f (i+1) := by
    unfold window f
    simp only [Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  simp_rw [he]
  rw [Finset.sum_range_sub']
  dsimp [f]
  rw [h1,h0,sub_zero]
  · push_cast; linarith [(abs_le.mp h).2]
  · push_cast; linarith [(abs_le.mp h).1]

def tile (χ : ℝ → ℝ) (x : Spatial) : ℝ := ∏ i, window χ (x i)

theorem partition {χ : ℝ → ℝ} (h0 : ∀ x ≤ 0, χ x = 0) (h1 : ∀ x ≥ 1, χ x = 1)
    (N : ℕ) (x : Spatial) (h : ‖x‖ ≤ (N:ℝ) - 1) :
    ∑ i ∈ box N, tile χ (x - center N i) = 1 := by
  have he (k : Fin 3) : |x k| ≤ (N:ℝ) - 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x k).trans h
  unfold box tile
  simp only [Pi.sub_apply,center]
  rw [← Finset.prod_univ_sum (fun _ : Fin 3 => Finset.range (2*N+1))
    (fun k i => window χ (x k - ((i:ℝ)-N)))]
  exact Finset.prod_eq_one fun k _ => partition_coord h0 h1 _ _ (he k)

lemma tile_support {χ : ℝ → ℝ} (h0 : ∀ x ≤ 0, χ x = 0) (h1 : ∀ x ≥ 1, χ x = 1)
    {x : Spatial} (hx : tile χ x ≠ 0) : ‖x‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro k
  have hn : window χ (x k) ≠ 0 := by
    intro he
    exact hx (Finset.prod_eq_zero (Finset.mem_univ k) he)
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · by_contra! h
    exact hn (by rw [window,h0 _ (by linarith),h0 _ (by linarith),sub_self])
  · by_contra! h
    exact hn (by rw [window,h1 _ (by linarith),h1 _ (by linarith),sub_self])

end Grid
end ChargeLimit
