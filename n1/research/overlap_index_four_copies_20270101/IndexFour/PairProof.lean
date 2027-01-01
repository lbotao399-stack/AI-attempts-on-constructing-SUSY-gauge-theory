import IndexFour.Section

namespace IndexFour
noncomputable section
namespace PairProof

variable {X : Type} [Fintype X] [DecidableEq X]

/-- At least one of the sixteen corners acts with scale at least 1/17. -/
theorem largeWeight (kept : LengthKept) (weights : Weights) (cube : CubeData)
    (S : Sites X) (link : ∀ m, Links (Level X m)) (hc : S.Cubes)
    (hs : Splits S link) (hd : Defect S (link 0) (1/120)) (j : ℕ) (y : Level X (4 * j)) :
    ∃ x, ∀ v : Pair, len v ≤ 17 * len (weight S link (4 * j) y x * v) := by
  let z := base (4 * j) y
  obtain ⟨P, he, corners, s, unit, near⟩ := cube X S (link 0) hc hd z
  obtain ⟨expand, scale, support, inside⟩ := weights X S link (4 * j) y
  have hy := inside P he
  have lower := kept X S link hs P s unit near j y hy
  let A := Finset.univ.image (corner S z)
  have card : A.card ≤ 16 := by
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_fun]
  let f := fun x => weight S link (4 * j) y x * s x
  have outside (x : X) (hx : x ∉ A) : f x = 0 := by
    have hn : ¬ P.vert x := by
      intro h
      obtain ⟨c, rfl⟩ := corners x h
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    exact (congrArg (· * s x) (support P x hy hn)).trans (zero_mul _)
  by_contra! bad
  have bound (x : X) : len (f x) ≤ 1/17 := by
    by_cases hx : P.vert x
    · obtain ⟨r, _, eq⟩ := scale x
      obtain ⟨v, hv⟩ := bad x
      rw [eq] at hv
      unfold f
      rw [eq, unit x hx, mul_one]
      by_contra! hr
      linarith [mul_le_mul_of_nonneg_right hr.le (len_nonneg v)]
    · unfold f
      rw [support P x hy hx, zero_mul, len_zero]
      norm_num
  have upper : len (pull S link s (4 * j) y) ≤ 16/17 := by
    rw [expand, ← Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => outside x hx)]
    calc
      _ ≤ ∑ x ∈ A, len (f x) := len_sum A f
      _ ≤ ∑ _x ∈ A, (1/17 : ℝ) := Finset.sum_le_sum fun x _ => bound x
      _ ≤ 16/17 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        linarith [show (A.card : ℝ) ≤ 16 by exact_mod_cast card]
  have h := pow_le_pow_left₀ (len_nonneg _) upper 2
  rw [len_sq] at h
  linarith

/-- Each split triples the number of sites. -/
theorem cardLevel (X : Type) [Fintype X] (m : ℕ) :
    Fintype.card (Level X m) = Fintype.card X * 3 ^ m := by
  induction m with
  | zero => change Fintype.card X = _; simp
  | succ m ih =>
    change Fintype.card (Level X m × Fin 3) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ, mul_assoc]

/-- Grid size for the eight real coordinates of the pair. -/
def grid (n j : ℕ) := (n + 1) * 3 ^ ((j + 1) / 2)

theorem gridLarge (X : Type) [Fintype X] (j : ℕ) :
    Fintype.card (Level X (4 * j)) < grid (Fintype.card X) j ^ 8 := by
  rw [cardLevel, grid, mul_pow, ← pow_mul]
  have h : Fintype.card X < (Fintype.card X + 1) ^ 8 :=
    (Nat.lt_succ_self _).trans_le (le_self_pow₀ (by omega) (by decide))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
    (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) (by omega)))

/-- After cancellation of the grid factor, the edge estimate decays as 3^(-⌊j/2⌋). -/
theorem eventuallySmall (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, ∀ j ≥ J, 2 * ((1/3 : ℝ) ^ j * (2 + 1/5)) ≤ ε * (1 / (102 * grid n j)) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * (2 + 1/5) * 102 * (n + 1 : ℝ) / ε) (by norm_num : (1 : ℝ) < 3)
  refine ⟨2 * N, fun j hj => ?_⟩
  have h := (div_lt_iff₀ hε).mp (hN.trans_le (pow_le_pow_right₀ (by norm_num) (show N ≤ j / 2 by omega)))
  have splitPow : (3 : ℝ) ^ j = 3 ^ ((j + 1) / 2) * 3 ^ (j / 2) := by
    rw [← pow_add, show (j + 1) / 2 + j / 2 = j by omega]
  unfold grid
  push_cast
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), div_pow, one_pow, splitPow,
    div_mul_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right h.le (by positivity : 0 ≤ (3 : ℝ) ^ ((j + 1) / 2)) using 1 <;> ring

omit [Fintype X] [DecidableEq X] in
/-- Every edge stays in the refinement of the whole lattice. -/
theorem wholeEdge (S : Sites X) (m : ℕ) :
    ∀ ν x, ((Patch.whole S).level m).edge ν x := by
  induction m with
  | zero => exact fun _ _ => True.intro
  | succ m ih =>
    intro ν x
    rw [Patch.level]
    simp [Patch.split, ih]

/-- A section bounded by one starts with edge differences at most two. -/
theorem initialNear (S : Sites X) (U : Links X) (s : X → Pair) (hb : ∀ x, len (s x) ≤ 1) :
    Near S (Patch.whole S) U s 2 := by
  intro ν x _
  have sub (a b : Pair) : len (a - b) ≤ len a + len b := by
    rw [len_flat, flat_sub, len_flat, len_flat]
    exact norm_sub_le _ _
  refine (sub _ _).trans ?_
  rw [len_link]
  linarith [hb (S.step ν x), hb x]

def normalized (a : Pair) : Pair := (len a : ℂ)⁻¹ • a

theorem unitLen (a : Pair) (ha : 0 < len a) : len (normalized a) = 1 := by
  rw [normalized, len_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ ha.ne']

theorem rescale (a : Pair) (ha : 0 < len a) : (len a : ℂ) • normalized a = a := by
  have h : (len a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [normalized, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Normalization costs a factor of at most two divided by the length at the starting site. -/
theorem normalizedEdge (a b : Pair) (ha : 0 < len a) (hb : 0 < len b) :
    len b * len (normalized a - normalized b) ≤ 2 * len (a - b) := by
  have rev : |len b - len a| ≤ len (a - b) := by
    rw [len_sub_comm, len_flat, len_flat, len_flat, flat_sub]
    exact abs_norm_sub_norm_le _ _
  have iden : (len b : ℂ) • (normalized a - normalized b) =
      ((len b - len a : ℝ) : ℂ) • normalized a + (a - b) := by
    rw [smul_sub, Complex.ofReal_sub, sub_smul, rescale a ha, rescale b hb]
    abel
  calc
    _ = len ((len b : ℂ) • (normalized a - normalized b)) := by
      rw [len_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    _ ≤ _ := by
      rw [iden]
      refine (len_add _ _).trans ?_
      rw [len_smul, unitLen a ha, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith

/-- A positive lower bound and small edge differences give an almost parallel unit pair. -/
theorem makeParallel (S : Sites X) (U : Links X) (p : X → Pair) {δ D ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (lower : ∀ x, δ ≤ len (p x))
    (edges : ∀ x μ, len ((fund U x μ).1 * p (S.step μ x) - p x) ≤ D)
    (small : 2 * D ≤ ε * δ) : Parallel S U (fun x => normalized (p x)) ε := by
  have pos (x : X) := hδ.trans_le (lower x)
  constructor
  · intro x
    rw [← len_sq, unitLen _ (pos x), one_pow]
  · intro x μ
    rw [← len_sq]
    apply pow_le_pow_left₀ (len_nonneg _)
    apply le_of_mul_le_mul_left _ (pos x)
    have ha : 0 < len ((fund U x μ).1 * p (S.step μ x)) := by rw [len_link]; exact pos _
    have commute (a : Pair) : (fund U x μ).1 * normalized a = normalized ((fund U x μ).1 * a) := by
      rw [normalized, normalized, len_link, mul_smul_comm]
    rw [commute]
    exact (normalizedEdge _ _ ha (pos x)).trans
      ((mul_le_mul_of_nonneg_left (edges x μ) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (small.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (lower x) hε.le)))

end PairProof
open PairProof

/-- Compose the local interpolation bounds and finite counting to construct the pair. -/
theorem pairExists_of : EdgeDecay → LengthKept → Weights → CubeData → Count → PairExists := by
  intro decay kept weights cube count X _ _ S U link hc ref ε hε
  have hd : Defect S (link 0) (1/120) := by
    have d := ref.small 0
    rw [pow_zero] at d
    exact d
  obtain ⟨J, hJ⟩ := eventuallySmall (Fintype.card X) hε
  refine ⟨J, fun j hj => ?_⟩
  let K := grid (Fintype.card X) j
  have hK : 0 < K := by unfold K grid; positivity
  obtain ⟨s, hb, lower⟩ := count X (Level X (4 * j)) (weight S link (4 * j)) K
    (largeWeight kept weights cube S link hc ref.split hd j) (gridLarge X j)
  have near := decay X S link ref.split (Patch.whole S) s 1 2 (by norm_num) (by norm_num)
    (fun x _ => hb x) (initialNear S (link 0) s hb) j
  refine ⟨_, makeParallel _ _ (pull S link s (4 * j)) (δ := 1 / (102 * K)) (by positivity) hε ?_ ?_ (hJ j hj)⟩
  · intro y
    rw [(weights X S link (4 * j) y).1 s]
    exact lower y
  · exact fun x μ => near μ x (wholeEdge S _ μ x)

end
end IndexFour

example : IndexFour.EdgeDecay → IndexFour.LengthKept → IndexFour.Weights → IndexFour.CubeData → IndexFour.Count → IndexFour.PairExists :=
  IndexFour.pairExists_of
#print axioms IndexFour.pairExists_of
