import TargetReconstruction.Statements.SourceRecursion

/-! Uniform scalar estimates for the two directions of the recursion. -/

open Finset
namespace TargetReconstruction.Recursion

variable {ι : Type} {A : Schedule ι} {D : Type*}
  {U W : D → ℕ → Prop} {f g : D → ℕ → ℝ} {x y : ℝ}

/-- An estimate uniform in the data, allowing any positive loss in the exponent. -/
structure bd_Bound (A : Schedule ι) (U : D → ℕ → Prop) (f : D → ℕ → ℝ) (x : ℝ) : Prop where
  nn : ∀ d s, 0 ≤ f d s
  get : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ d s, U d s → f d s ≤ C * A.M s ^ (x + δ)

variable (a : A.Admissible)

include a

/-- Every scale is at least one. -/
lemma bd_one (s : ℕ) : 1 ≤ A.M s := one_le_prod fun _ _ => a.one_le_L _

/-- Real powers at a scale have positive base. -/
lemma bd_pos (s : ℕ) : 0 < A.M s := zero_lt_one.trans_le (bd_one a s)

/-- The ratio at a step is positive. -/
lemma bd_L (s : ℕ) : 0 < A.L (s+1) := zero_lt_one.trans_le (a.one_le_L _)

omit a in
/-- Passing to the next scale inserts one ratio. -/
lemma bd_step (A : Schedule ι) (s : ℕ) : A.M (s+1) = A.M s * A.L (s+1) :=
  prod_range_succ _ _

/-- A schedule growth estimate is a bound of exponent zero. -/
lemma bd_growth {b : ℕ → ℝ} (hb : ∀ s, 0 ≤ b s)
    (hg : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ s, b s ≤ C * A.M s ^ δ) :
    bd_Bound A U (fun _ s => b s) 0 := by
  refine ⟨fun _ => hb, fun δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := hg δ hδ
  refine ⟨max C 0, le_max_right _ _, fun _ s _ => ?_⟩
  rw [zero_add]
  exact (hC s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_pos_of_pos (bd_pos a s) _).le)

/-- Constants grow with exponent zero. -/
lemma bd_const {c : ℝ} (hc : 0 ≤ c) : bd_Bound A U (fun _ _ => c) 0 := by
  apply bd_growth a (fun _ => hc)
  exact fun δ hδ => ⟨c, fun s => le_mul_of_one_le_right hc
    (Real.one_le_rpow (bd_one a s) hδ.le)⟩

omit a in
/-- A pointwise upper bound suffices on the specified levels. -/
lemma bd_Bound.bd_le (hf : bd_Bound A U f x) (hg : ∀ d s, 0 ≤ g d s)
    (h : ∀ d s, W d s → U d s ∧ g d s ≤ f d s) : bd_Bound A W g x := by
  refine ⟨hg, fun δ hδ => ?_⟩
  obtain ⟨C, c, b⟩ := hf.get δ hδ
  exact ⟨C, c, fun d s w => (h d s w).2.trans (b d s (h d s w).1)⟩

omit a in
/-- Sums preserve a common exponent. -/
lemma bd_Bound.bd_add (hf : bd_Bound A U f x) (hg : bd_Bound A U g x) :
    bd_Bound A U (fun d s => f d s + g d s) x := by
  refine ⟨fun d s => add_nonneg (hf.nn d s) (hg.nn d s), fun δ hδ => ?_⟩
  obtain ⟨B, b, hb⟩ := hf.get δ hδ
  obtain ⟨C, c, hc⟩ := hg.get δ hδ
  refine ⟨B+C, add_nonneg b c, fun d s u => ?_⟩
  rw [add_mul]
  exact add_le_add (hb d s u) (hc d s u)

/-- Split the allowed loss equally between two factors. -/
lemma bd_Bound.bd_mul (hf : bd_Bound A U f x) (hg : bd_Bound A U g y) :
    bd_Bound A U (fun d s => f d s * g d s) (x+y) := by
  refine ⟨fun d s => mul_nonneg (hf.nn d s) (hg.nn d s), fun δ hδ => ?_⟩
  obtain ⟨B, b, hb⟩ := hf.get _ (half_pos hδ)
  obtain ⟨C, c, hc⟩ := hg.get _ (half_pos hδ)
  refine ⟨B*C, mul_nonneg b c, fun d s u => ?_⟩
  refine (mul_le_mul (hb d s u) (hc d s u) (hg.nn d s)
    ((hf.nn d s).trans (hb d s u))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (bd_pos a s)]
  ring_nf

/-- A factor with exponent zero costs no fixed power. -/
lemma bd_Bound.bd_scale (hf : bd_Bound A U f 0) (hg : bd_Bound A U g x) :
    bd_Bound A U (fun d s => f d s * g d s) x := by
  simpa only [zero_add] using hf.bd_mul a hg

/-- Fixed powers of a slow factor are slow. -/
lemma bd_Bound.bd_pow (hf : bd_Bound A U f 0) (n : ℕ) :
    bd_Bound A U (fun d s => f d s ^ n) 0 := by
  induction n with
  | zero => simpa using (bd_const (U := U) a (show (0:ℝ) ≤ 1 by norm_num))
  | succ n ih => simpa only [pow_succ] using ih.bd_scale a hf

/-- The exponents of a finite product add. -/
lemma bd_prod {α : Type*} (t : Finset α) (F : α → D → ℕ → ℝ) (w : α → ℝ)
    (h : ∀ i ∈ t, bd_Bound A U (F i) (w i)) :
    bd_Bound A U (fun d s => ∏ i ∈ t, F i d s) (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (bd_const (U := U) a (show (0:ℝ) ≤ 1 by norm_num))
  | @insert i t hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).bd_mul a (ih fun j hj => h j (mem_insert_of_mem hj))

omit a in
/-- A finite sum of terms with the same exponent keeps that exponent. -/
lemma bd_sum {α : Type*} (t : Finset α) (F : α → D → ℕ → ℝ)
    (h : ∀ i ∈ t, bd_Bound A U (F i) x) :
    bd_Bound A U (fun d s => ∑ i ∈ t, F i d s) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨by simp, fun _ _ => ⟨0, le_rfl, by simp⟩⟩
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).bd_add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Any fixed real power of a ratio is slow. -/
lemma bd_ratioPow (y : ℝ) : bd_Bound A U (fun _ s => A.L (s+1) ^ y) 0 := by
  have h : bd_Bound A U (fun _ s => A.L (s+1)) 0 :=
    bd_growth a (fun s => (bd_L a s).le) a.L_growth
  apply (h.bd_pow a ⌈y⌉₊).bd_le (fun _ s => (Real.rpow_pos_of_pos (bd_L a s) _).le)
  intro d s u
  refine ⟨u, ?_⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (a.one_le_L _) (Nat.le_ceil y)

/-- Shifting a bound back by one level preserves the exponent. -/
lemma bd_Bound.bd_shift (hf : bd_Bound A U f x) (h : ∀ d s, W d s → U d (s+1)) :
    bd_Bound A W (fun d s => f d (s+1)) x := by
  refine ⟨fun d s => hf.nn d _, fun δ hδ => ?_⟩
  obtain ⟨C, c, hc⟩ := hf.get _ (half_pos hδ)
  obtain ⟨B, b, hb⟩ := (bd_ratioPow (U := W) a (x+δ/2)).get _ (half_pos hδ)
  refine ⟨C*B, mul_nonneg c b, fun d s u => ?_⟩
  specialize hb d s u
  rw [zero_add] at hb
  refine (hc d _ (h d s u)).trans ?_
  rw [bd_step, Real.mul_rpow (bd_pos a s).le (bd_L a s).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (Real.rpow_pos_of_pos (bd_pos a s) _).le) c).trans_eq ?_
  rw [show x + δ = (x + δ/2) + δ/2 by ring, Real.rpow_add (bd_pos a s) (x+δ/2) (δ/2)]
  ring


variable {I : Finset ι}

/-- Beyond the reference level every step at least doubles the scale. -/
lemma bd_double (hi : I.Nonempty) {s : ℕ} (hr : A.r I ≤ s) : 2 ≤ A.L (s+1) := by
  have h := a.ratio I hi s hr
  have hk := a.one_le_k s
  have h1 : 1 ≤ (1 + A.k s ^ 2) * A.k s :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) hk
  have h2 := (Real.rpow_le_rpow_of_exponent_le (a.one_le_L (s+1))
    (show (-1 : ℝ) ≤ -(17/20) by norm_num)).trans
    ((le_mul_of_one_le_left (Real.rpow_pos_of_pos (bd_L a s) _).le h1).trans h)
  rw [Real.rpow_neg (bd_L a s).le, Real.rpow_one, ← one_div, div_le_iff₀ (bd_L a s)] at h2
  linarith

/-- The number of levels is slow because each step adds a fixed positive increment. -/
lemma bd_count (hi : I.Nonempty) : bd_Bound A U (fun _ s => (s : ℝ)) 0 := by
  apply bd_growth a (fun _ => Nat.cast_nonneg _)
  intro δ hδ
  have ht : 0 < (2 : ℝ)^δ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  let C := (A.r I : ℝ) + 1 / ((2 : ℝ)^δ - 1)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C, fun s => ?_⟩
  induction s with
  | zero => simpa using mul_nonneg hc (Real.rpow_pos_of_pos (bd_pos a 0) δ).le
  | succ s ih =>
    have hM := Real.one_le_rpow (bd_one a (s+1)) hδ.le
    by_cases hr : s < A.r I
    · refine le_trans ?_ (le_mul_of_one_le_right hc hM)
      exact (show ((s+1 : ℕ) : ℝ) ≤ A.r I by exact_mod_cast hr).trans
        (le_add_of_nonneg_right (by positivity))
    have hC : 1 ≤ C * A.M s ^ δ * ((2:ℝ)^δ - 1) :=
      (div_le_iff₀ ht).mp ((le_add_of_nonneg_left (Nat.cast_nonneg (A.r I))).trans
        (le_mul_of_one_le_right hc (Real.one_le_rpow (bd_one a s) hδ.le)))
    rw [Nat.cast_succ, bd_step, Real.mul_rpow (bd_pos a s).le (bd_L a s).le, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) (bd_double a hi (le_of_not_gt hr)) hδ.le)
      (mul_nonneg hc (Real.rpow_pos_of_pos (bd_pos a s) _).le))
    linarith

variable {N : D → ℕ}

/-- The kernel gain absorbs the scale change and the projection, leaving a contraction. -/
lemma bd_contract (hi : I.Nonempty) {s : ℕ} (hr : A.r I ≤ s)
    {δ C : ℝ} (hδ : δ ≤ 1/10) (hc : 0 ≤ C) :
    (1 + A.k s ^ 2) * A.k s * A.L (s+1) ^ (-1 - A.e I) *
      (2*C * A.M (s+1) ^ (A.e I + δ)) ≤ 1/4 * (2*C * A.M s ^ (A.e I + δ)) := by
  have hk := zero_le_one.trans (a.one_le_k s)
  have h := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (a.one_le_L (s+1))
      (show -1 - A.e I + (A.e I + δ) ≤ -(17/20) by linarith))
    (show 0 ≤ (1 + A.k s ^ 2) * A.k s by positivity)).trans (a.ratio I hi s hr)
  rw [Real.rpow_add (bd_L a s)] at h
  rw [bd_step, Real.mul_rpow (bd_pos a s).le (bd_L a s).le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (mul_nonneg (by positivity : 0 ≤ 2*C) (Real.rpow_pos_of_pos (bd_pos a s) (A.e I + δ)).le))
  ring

/-- A terminal value of zero and a bounded forcing give a uniform downward bound. -/
lemma bd_down (hi : I.Nonempty) (hf : bd_Bound A (fun d s => A.r I ≤ s ∧ s < N d) f (A.e I))
    (hg : ∀ d s, 0 ≤ g d s) (top : ∀ d, g d (N d) = 0)
    (step : ∀ d s, A.r I ≤ s → s < N d → g d s ≤
      (1 + A.k s ^ 2) * A.k s * A.L (s+1) ^ (-1 - A.e I) * g d (s+1) + f d s) :
    bd_Bound A (fun d s => A.r I ≤ s ∧ s ≤ N d) g (A.e I) := by
  refine ⟨hg, fun ε he => ?_⟩
  let δ := min ε (1/10)
  obtain ⟨C, c, hC⟩ := hf.get δ (lt_min he (by norm_num))
  refine ⟨2*C, by positivity, fun d s hs => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (bd_one a s)
      (add_le_add_right (show δ ≤ ε from min_le_left ..) (A.e I))) (by positivity : 0 ≤ 2*C))
  obtain ⟨hr, hn⟩ := hs
  induction hn using Nat.decreasingInduction with
  | self =>
    rw [top]
    exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos (bd_pos a _) _).le
  | of_succ s hn ih =>
    have hk := zero_le_one.trans (a.one_le_k s)
    have hL := bd_L a s
    have hq := (mul_le_mul_of_nonneg_left (ih (by omega))
      (show 0 ≤ (1 + A.k s ^ 2) * A.k s * A.L (s+1) ^ (-1 - A.e I) by positivity)).trans
      (bd_contract a hi hr (min_le_right ε (1/10)) c)
    refine (step d s hr hn).trans ((add_le_add hq (hC d s ⟨hr, hn⟩)).trans ?_)
    linarith [mul_nonneg c (Real.rpow_pos_of_pos (bd_pos a s) (A.e I + δ)).le]

/-- The inverse factors accumulate in a single prefix product on the upward pass. -/
lemma bd_up (hi : I.Nonempty) (hf : bd_Bound A (fun d s => A.r I ≤ s ∧ s < N d) f (A.e I))
    (hg : ∀ d s, 0 ≤ g d s) (base : ∀ d, g d (A.r I) ≤ A.c₀)
    (step : ∀ d s, A.r I ≤ s → s < N d →
      g d (s+1) ≤ A.h s * A.L (s+1) ^ A.e I * (g d s + f d s)) :
    bd_Bound A (fun d s => A.r I ≤ s ∧ s ≤ N d) g (A.e I) := by
  refine ⟨hg, fun ε he => ?_⟩
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  obtain ⟨C, c, hC⟩ := hf.get δ hd
  let y := A.e I + δ
  let B := |A.c₀| / A.M (A.r I) ^ y
  have mp (s) := Real.rpow_pos_of_pos (bd_pos a s) y
  have b : 0 ≤ B := div_nonneg (abs_nonneg _) (mp _).le
  let H := fun s => ∏ i ∈ range s, A.h i
  have ho (s) : 1 ≤ H s := one_le_prod fun _ _ => a.one_le_h _
  have hH : bd_Bound A (fun d s => A.r I ≤ s ∧ s ≤ N d) (fun _ s => H s) 0 :=
    bd_growth a (fun s => zero_le_one.trans (ho s)) a.h_growth
  have hB := hH.bd_scale a ((bd_const a b).bd_add ((bd_count a hi).bd_scale a (bd_const a c)))
  obtain ⟨K, k, hk⟩ := hB.get δ hd
  refine ⟨K, k, fun d s hs => ?_⟩
  have aux : g d s ≤ H s * (B + s*C) * A.M s ^ y := by
    obtain ⟨hr, hn⟩ := hs
    induction s, hr using Nat.le_induction with
    | base =>
      refine (base d).trans ((le_abs_self _).trans ?_)
      rw [← div_le_iff₀ (mp _)]
      exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (A.r I : ℝ)*C))
        (le_mul_of_one_le_left (by positivity) (ho _))
    | succ s hr ih =>
      have hl := bd_L a s
      have hh := zero_le_one.trans (a.one_le_h s)
      have hz := (hC d s ⟨hr, by omega⟩).trans
        (le_mul_of_one_le_left (mul_nonneg c (mp s).le) (ho s))
      refine (step d s hr (by omega)).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (ih (by omega)) hz) (by positivity)).trans ?_)
      have hH' : H (s+1) = H s * A.h s := prod_range_succ _ _
      rw [hH', Nat.cast_succ, bd_step, Real.mul_rpow (bd_pos a s).le hl.le]
      have ht : 0 ≤ H s := zero_le_one.trans (ho s)
      have hm := mp s
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (a.one_le_L (s+1))
          (show A.e I ≤ y from le_add_of_nonneg_right hd.le)) hm.le) (by positivity))
      ring
  specialize hk d s hs
  rw [zero_add] at hk
  refine aux.trans ((mul_le_mul_of_nonneg_right hk (mp s).le).trans_eq ?_)
  rw [mul_assoc, ← Real.rpow_add (bd_pos a s)]
  unfold y δ
  ring_nf

end TargetReconstruction.Recursion
