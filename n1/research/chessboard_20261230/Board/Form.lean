import Board.Value

/-!
# The scalar product of words and an iteration

`IP` is the sesquilinear form of reflection positivity on finite sums of words at positive times. It satisfies the inequality of Cauchy and Schwarz (`cs`).
If maps `φ n` of words satisfy `⟨φ n i, φ n j⟩ = ⟨i, φ (2 n) j⟩` and the matrix elements of `φ n` grow at most like `Rⁿ`, then `⟨x, φ 1 x⟩ ≤ R ⟨x, x⟩`
for all sums `x` (`iterate`). The constants in the matrix elements do not matter. So translations to later times are contractions (`contract`).
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes ComplexConjugate

noncomputable section
namespace Board

theorem flip_eq (x : E4) : FieldNodes.flip x = BoundsSplit.flip 0 x := by
  ext ν
  rw [flip_apply]
  unfold FieldNodes.flip e0
  simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
  by_cases h : ν = 0
  · subst h; simp; ring
  · simp [h]

/-- The reflected word. -/
def rf (o : Ops) (w : Wd) : Wd := reflW (fun _ => o.star) 0 w

theorem rf_append (o : Ops) (u v : Wd) : rf o (u ++ v) = rf o v ++ rf o u := by simp [rf, reflW]

theorem reflected_rf (o : Ops) (w : Wd) : Reflected o w (rf o w) := by
  unfold Reflected rf reflW
  rw [List.reverse_reverse, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun p _ => ⟨rfl, fun x => ?_⟩
  show star (p.2 (BoundsSplit.flip 0 (FieldNodes.flip x))) = _
  rw [flip_eq, BoundsSplit.flip_flip]; rfl

theorem eq_rf {o : Ops} {w w' : Wd} (h : Reflected o w w') : w' = rf o w := by
  have : w'.reverse = w.map (reflM (fun _ => o.star) 0) := by
    unfold Reflected at h
    generalize w'.reverse = v at h
    induction h with
    | nil => rfl
    | @cons p q w v h _ ih =>
      rw [List.map_cons, ← ih]
      congr 1
      refine Prod.ext h.1 (SchwartzMap.ext fun x => ?_)
      have := h.2 (FieldNodes.flip x)
      rw [flip_eq, flip_eq, BoundsSplit.flip_flip] at this
      exact this
  unfold rf reflW
  rw [← this, List.reverse_reverse]

theorem eq_moved {y : E4} {w w' : Wd} (h : Moved y w w') : w' = w.map (shiftM y) := by
  induction h with
  | nil => rfl
  | @cons p q w v h _ ih =>
    rw [List.map_cons, ← ih]
    congr 1
    refine Prod.ext h.1 (SchwartzMap.ext fun x => ?_)
    have := h.2 (x - y)
    rwa [sub_add_cancel] at this

theorem moved_shift (y : E4) (w : Wd) : Moved y w (w.map (shiftM y)) := by
  unfold Moved
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun p _ => ⟨rfl, fun x => by show p.2 (x + y - y) = _; rw [add_sub_cancel_right]⟩

theorem rf_shift (o : Ops) (y : E4) (w : Wd) : rf o (w.map (shiftM y)) = (rf o w).map (shiftM (BoundsSplit.flip 0 y)) := by
  unfold rf reflW
  rw [List.map_reverse, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun p _ => Prod.ext rfl (SchwartzMap.ext fun x => ?_))
  show star (p.2 (BoundsSplit.flip 0 x - y)) = star (p.2 (BoundsSplit.flip 0 (x - BoundsSplit.flip 0 y)))
  have e : BoundsSplit.flip 0 (x - BoundsSplit.flip 0 y) = BoundsSplit.flip 0 x - y := by rw [map_sub, BoundsSplit.flip_flip]
  rw [e]

/-- The translation in time by `t`. -/
def later (t : ℝ) (w : Wd) : Wd := w.map (shiftM (t • e0))

theorem later_later (t t' : ℝ) (w : Wd) : later t (later t' w) = later (t + t') w := by
  unfold later
  rw [List.map_map]
  exact List.map_congr_left fun p _ => by rw [comp_apply, shiftM_shiftM, add_smul]

theorem later_zero (w : Wd) : later 0 w = w := by
  unfold later
  exact (List.map_congr_left fun p _ => by rw [zero_smul, shiftM_zero]; rfl).trans (List.map_id _)

theorem later_append (t : ℝ) (u v : Wd) : later t (u ++ v) = later t u ++ later t v := List.map_append

theorem e0_apply (t : ℝ) (μ : Fin 4) : (t • e0) μ = if μ = 0 then t else 0 := by
  simp [e0, EuclideanSpace.single_apply]

theorem rf_later (o : Ops) (t : ℝ) (w : Wd) : rf o (later t w) = later (-t) (rf o w) := by
  unfold later
  rw [rf_shift]
  refine congrArg (fun v => (rf o w).map (shiftM v)) ?_
  ext μ
  rw [flip_apply, e0_apply, e0_apply]
  split <;> simp

/-- A compactly supported function, translated. -/
theorem compact_shift {f : Test} (h : HasCompactSupport f) (y : E4) : HasCompactSupport (shiftT y f) :=
  h.comp_homeomorph (Homeomorph.subRight y)

theorem compact_refl {f : Test} (h : HasCompactSupport f) (μ : Fin 4) : HasCompactSupport (reflT μ f) := by
  have : HasCompactSupport fun x => f (BoundsSplit.flip μ x) := h.comp_homeomorph (BoundsSplit.flip μ).toHomeomorph
  exact this.comp_left (g := star) (star_zero _)

theorem later_ordered {t : ℝ} {w : Wd} (h : Ordered w) : Ordered (later t w) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact compact_shift (h.1 q hq) _
  · unfold later
    rw [List.pairwise_map]
    refine h.2.imp fun {p q} hpq x hx y hy => ?_
    have := hpq _ (shiftT_supp hx) _ (shiftT_supp hy)
    rw [PiLp.sub_apply, PiLp.sub_apply] at this
    linarith

theorem later_supp {t : ℝ} {w : Wd} {p : Mark} (hp : p ∈ later t w) {x : E4} (hx : x ∈ tsupport p.2) :
    ∃ q ∈ w, ∃ y ∈ tsupport q.2, x 0 = y 0 + t := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  refine ⟨q, hq, _, shiftT_supp hx, ?_⟩
  rw [PiLp.sub_apply, e0_apply, if_pos rfl]; ring

theorem later_positive {t : ℝ} (ht : 0 ≤ t) {w : Wd} (h : Positive w) : Positive (later t w) :=
  ⟨later_ordered h.1, fun p hp x hx => by
    obtain ⟨q, hq, y, hy, e⟩ := later_supp hp hx
    have := h.2 q hq y hy; linarith⟩

theorem rf_ordered {o : Ops} {w : Wd} (h : Ordered w) : Ordered (rf o w) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp); exact compact_refl (h.1 q hq) 0
  · unfold rf reflW
    rw [List.pairwise_reverse, List.pairwise_map]
    refine h.2.imp fun {p q} hpq x hx y hy => ?_
    have := hpq _ (reflT_supp hy) _ (reflT_supp hx)
    rw [flip_apply, if_pos rfl, flip_apply, if_pos rfl] at this
    linarith

theorem rf_supp {o : Ops} {w : Wd} {p : Mark} (hp : p ∈ rf o w) {x : E4} (hx : x ∈ tsupport p.2) : ∃ q ∈ w, ∃ y ∈ tsupport q.2, x 0 = -y 0 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  refine ⟨q, hq, _, reflT_supp hx, ?_⟩
  rw [flip_apply, if_pos rfl, neg_neg]

theorem ordered_append {u v : Wd} (hu : Ordered u) (hv : Ordered v) (h : ∀ p ∈ u, ∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 < y 0) :
    Ordered (u ++ v) :=
  ⟨fun p hp => (List.mem_append.1 hp).elim (hu.1 p) (hv.1 p), List.pairwise_append.2 ⟨hu.2, hv.2, h⟩⟩

theorem join_ordered {o : Ops} {u v : Wd} (hu : Positive u) (hv : Positive v) : Ordered (rf o u ++ v) :=
  ordered_append (rf_ordered hu.1) hv.1 fun p hp q hq x hx y hy => by
    obtain ⟨r, hr, z, hz, e⟩ := rf_supp hp hx
    have h1 := hu.2 r hr z hz
    have h2 := hv.2 q hq y hy
    linarith

/-- Words at positive times. -/
abbrev Pos := {w : Wd // Positive w}

/-- Translation of positive words. -/
def Pos.later (t : ℝ) (ht : 0 ≤ t) (w : Pos) : Pos := ⟨Board.later t w.1, later_positive ht w.2⟩

section form
variable {P : Programme} (s : Selection P.R) {G : Points} {o : Ops}

/-- The scalar product of two words. -/
def ip (o : Ops) (u v : Wd) : ℂ := val s.S (rf o u ++ v)

/-- The scalar product of two sums of words. -/
def IP (o : Ops) (x y : Pos →₀ ℂ) : ℂ := x.sum fun i a => y.sum fun j b => conj a * b * ip s o i.1 j.1

variable (h : PointClauses s.S G o) (hr : ReflectionClauses s.S G o)
include h hr

theorem ip_symm (u v : Pos) : conj (ip s o v.1 u.1) = ip s o u.1 v.1 := by
  have h1 := hr.real _ _ (join_ordered v.2 u.2) (reflected_rf o (rf o v.1 ++ u.1))
  unfold ip
  rw [← h1, rf_append]
  have h2 : Same G (rf o u.1 ++ v.1) (rf o u.1 ++ rf o (rf o v.1)) := by
    refine List.rel_append (List.forall₂_same.2 fun p _ => ⟨rfl, by rw [sub_self]; exact zero_mem _⟩) ?_
    have : rf o (rf o v.1) = v.1.map fun p => (o.star (o.star p.1), p.2) := by
      unfold rf reflW
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      exact List.map_congr_left fun p _ => Prod.ext rfl (reflT_reflT _ _)
    rw [this, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun p _ => ⟨rfl, ?_⟩
    rw [← neg_mem_iff, neg_sub]; exact hr.star_star p.1
  exact (val_same s h h2 (join_ordered u.2 v.2)).2

omit h in
theorem IP_nonneg (x : Pos →₀ ℂ) : 0 ≤ (IP s o x x).re := by
  classical
  let e := x.support.equivFin.symm
  have := hr.positive x.support.card (fun i => x (e i)) (fun i => (e i).1.1) (fun i => rf o (e i).1.1) (fun i => (e i).1.2) fun i => reflected_rf o _
  unfold form at this
  convert this using 2
  unfold IP Finsupp.sum
  rw [← Finset.sum_coe_sort, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ j ∈ x.support, conj (x (e i)) * x j * ip s o (e i).1.1 j.1 = _
  rw [← Finset.sum_coe_sort, ← e.sum_comp]
  rfl

/-- The form as a semi-inner product. -/
def core : PreInnerProductSpace.Core ℂ (Pos →₀ ℂ) where
  inner := IP s o
  conj_inner_symm x y := by
    unfold IP Finsupp.sum
    rw [map_sum, Finset.sum_comm]
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, Complex.conj_conj, ip_symm s h hr]; ring
  re_inner_nonneg x := IP_nonneg s hr x
  add_left x y z := by
    unfold IP
    rw [Finsupp.sum_add_index']
    · intro i; simp
    · intro i a b; rw [← Finsupp.sum_add]; refine Finset.sum_congr rfl fun j _ => ?_; beta_reduce; rw [map_add]; ring
  smul_left x y c := by
    unfold IP
    rw [Finsupp.sum_smul_index fun i => by simp, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [map_mul]; ring

/-- **The inequality of Cauchy and Schwarz.** -/
theorem cs (x y : Pos →₀ ℂ) : ‖IP s o x y‖ ^ 2 ≤ (IP s o x x).re * (IP s o y y).re := by
  letI := core s h hr
  have h1 := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  have h2 : ‖IP s o y x‖ = ‖IP s o x y‖ := by
    have := (core s h hr).conj_inner_symm x y
    rw [show IP s o x y = conj (IP s o y x) from this.symm]; exact (RCLike.norm_conj _).symm
  rw [sq]; nth_rw 2 [← h2]; exact h1

omit h hr in
theorem IP_map (φ ψ : Pos → Pos) (x y : Pos →₀ ℂ) : IP s o (x.mapDomain φ) (y.mapDomain ψ) =
    x.sum fun i a => y.sum fun j b => conj a * b * ip s o (φ i).1 (ψ j).1 := by
  unfold IP
  rw [Finsupp.sum_mapDomain_index]
  · refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [Finsupp.sum_mapDomain_index]
    · intro j; simp
    · intro j a b; ring
  · intro i; simp
  · intro i a b
    rw [← Finsupp.sum_add]; refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce; rw [map_add]; ring

omit s h hr in
theorem grow {a : ℕ → ℝ} {D R : ℝ} (hR : 0 ≤ R) (h0 : 0 ≤ a 0) (h1 : 0 ≤ a 1) (hs : ∀ n, a n ^ 2 ≤ a 0 * a (2 * n)) (hb : ∀ n, a n ≤ D * R ^ n) :
    a 1 ≤ R * a 0 := by
  rcases h0.eq_or_lt with e | h0
  · have := hs 1; rw [← e, zero_mul] at this; rw [← e, mul_zero]; nlinarith
  by_contra hc
  push_neg at hc
  have key : ∀ j, a 0 * (a 1 / a 0) ^ 2 ^ j ≤ a (2 ^ j) := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_one, mul_div_cancel₀ _ h0.ne']
    | succ j ih =>
      have h2 := hs (2 ^ j)
      have h3 : 0 ≤ a 0 * (a 1 / a 0) ^ 2 ^ j := by positivity
      have h4 := pow_le_pow_left₀ h3 ih 2
      have h5 := h4.trans h2
      rw [← pow_succ'] at h5
      rw [mul_pow, ← pow_mul, ← pow_succ, sq, mul_assoc] at h5
      exact le_of_mul_le_mul_left h5 h0
  rcases hR.eq_or_lt with e | hR
  · have := hb 1
    rw [← e, pow_one, mul_zero] at this
    rw [← e, zero_mul] at hc; linarith
  · have hq : 1 < a 1 / a 0 / R := by rw [lt_div_iff₀ hR, one_mul, lt_div_iff₀ h0]; exact hc
    have h2 : ∀ j, (a 1 / a 0 / R) ^ 2 ^ j ≤ D / a 0 := fun j => by
      rw [div_pow, div_le_div_iff₀ (by positivity) h0]
      have := (key j).trans (hb _); linarith
    have h3 := (tendsto_pow_atTop_atTop_of_one_lt hq).comp (Nat.tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨j, hj⟩ := (h3.eventually_gt_atTop (D / a 0)).exists
    exact absurd (h2 j) (not_le.2 hj)

/-- **Iteration of the inequality of Cauchy and Schwarz.** -/
theorem iterate (φ : ℕ → Pos → Pos) (h0 : ∀ i j : Pos, ip s o i.1 (φ 0 j).1 = ip s o i.1 j.1)
    (h2 : ∀ n, ∀ i j : Pos, ip s o (φ n i).1 (φ n j).1 = ip s o i.1 (φ (2 * n) j).1) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i j : Pos, ∃ D : ℝ, ∀ n, ‖ip s o i.1 (φ n j).1‖ ≤ D * R ^ n) (x : Pos →₀ ℂ) (h1 : 0 ≤ (IP s o x (x.mapDomain (φ 1))).re) :
    (IP s o x (x.mapDomain (φ 1))).re ≤ R * (IP s o x x).re := by
  have e : ∀ n, IP s o x (x.mapDomain (φ n)) = x.sum fun i a => x.sum fun j b => conj a * b * ip s o i.1 (φ n j).1 := fun n => by
    have := IP_map s (o := o) id (φ n) x x
    rwa [Finsupp.mapDomain_id] at this
  have e0 : IP s o x (x.mapDomain (φ 0)) = IP s o x x := by rw [e]; simp only [h0]; rfl
  choose D hD using hb
  have := grow (a := fun n => (IP s o x (x.mapDomain (φ n))).re) (D := x.sum fun i a => x.sum fun j b => ‖a‖ * ‖b‖ * D i j) hR ?_ h1 ?_ ?_
  · beta_reduce at this; rwa [e0] at this
  · beta_reduce; rw [e0]; exact IP_nonneg s hr x
  · intro n
    beta_reduce
    rw [e0]
    have h3 : IP s o x (x.mapDomain (φ (2 * n))) = IP s o (x.mapDomain (φ n)) (x.mapDomain (φ n)) := by
      rw [e, IP_map]; simp only [h2]
    rw [h3]
    refine le_trans ?_ (cs s h hr x _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · intro n
    beta_reduce
    rw [e]
    refine (Complex.re_le_norm _).trans ?_
    unfold Finsupp.sum
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    refine (mul_le_mul_of_nonneg_left (hD i j n) (mul_nonneg (norm_nonneg (x i)) (norm_nonneg (x j)))).trans_eq ?_
    beta_reduce; ring

variable (ht : TranslationClause G)
include ht

omit hr in
/-- A common translation in time. -/
theorem ip_later {t t' : ℝ} (i j : Wd) (hi : Positive i) (hj : Positive j) (h1 : 0 ≤ t) (h2 : 0 ≤ t') :
    ip s o (later t i) (later t' j) = ip s o i (later (t + t') j) := by
  unfold ip
  rw [rf_later]
  have o1 : Ordered (rf o i ++ later (t + t') j) := join_ordered hi (later_positive (add_nonneg h1 h2) hj)
  have e : later (-t) (rf o i ++ later (t + t') j) = later (-t) (rf o i) ++ later t' j := by
    rw [later_append, later_later, neg_add_cancel_left]
  rw [← e]
  exact val_shift h ht o1 _ (later_ordered o1)

/-- **Translations to later times are contractions.** -/
theorem contract {t : ℝ} (h0 : 0 ≤ t) (x : Pos →₀ ℂ) :
    (IP s o (x.mapDomain (Pos.later t h0)) (x.mapDomain (Pos.later t h0))).re ≤ (IP s o x x).re := by
  have hn : ∀ n : ℕ, 0 ≤ n * (2 * t) := fun n => by positivity
  have sq1 : ∀ (t : ℝ) (h0 : 0 ≤ t) (x : Pos →₀ ℂ), IP s o (x.mapDomain (Pos.later t h0)) (x.mapDomain (Pos.later t h0)) =
      x.sum fun i a => x.sum fun j b => conj a * b * ip s o i.1 (later (t + t) j.1) := fun t h0 x => by
    rw [IP_map]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg _ (ip_later s h ht i.1 j.1 i.2 j.2 h0 h0)
  have e : IP s o (x.mapDomain (Pos.later t h0)) (x.mapDomain (Pos.later t h0)) = IP s o x (x.mapDomain (Pos.later (((1 : ℕ) : ℝ) * (2 * t)) (hn 1))) := by
    have := IP_map s (o := o) id (Pos.later (((1 : ℕ) : ℝ) * (2 * t)) (hn 1)) x x
    rw [Finsupp.mapDomain_id] at this
    rw [this, sq1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show _ * ip s o i.1 (later (t + t) j.1) = _ * ip s o i.1 (later (((1 : ℕ) : ℝ) * (2 * t)) j.1)
    rw [Nat.cast_one, one_mul, two_mul]
  have key := iterate s h hr (fun n => Pos.later (n * (2 * t)) (hn n)) ?_ ?_ zero_le_one ?_ x ?_
  · rw [e]; simpa using key
  · intro i j; show ip s o i.1 (later (((0 : ℕ) : ℝ) * (2 * t)) j.1) = _
    rw [Nat.cast_zero, zero_mul, later_zero]
  · intro n i j
    show ip s o (later _ i.1) (later _ j.1) = ip s o i.1 (later _ j.1)
    rw [ip_later s h ht i.1 j.1 i.2 j.2 (hn n) (hn n)]
    congr 2; push_cast; ring
  · intro i j
    obtain ⟨C, hC⟩ := hr.bounded j.1 (rf o j.1) (fun t => later t j.1) j.2 (reflected_rf o _) fun t _ => moved_shift _ _
    refine ⟨√((ip s o i.1 i.1).re * C), fun n => ?_⟩
    rw [one_pow, mul_one]
    have h3 := cs s h hr (Finsupp.single i 1) ((Finsupp.single j 1).mapDomain (Pos.later (n * (2 * t)) (hn n)))
    rw [sq1] at h3
    simp only [IP, Finsupp.mapDomain_single, Finsupp.sum_single_index, map_one, map_zero, mul_zero, zero_mul, one_mul] at h3
    have h4 := hC (n * (2 * t) + n * (2 * t)) (add_nonneg (hn n) (hn n))
    have h5 : 0 ≤ (ip s o i.1 i.1).re := by
      have := IP_nonneg s hr (Finsupp.single i 1)
      simpa [IP, Finsupp.sum_single_index] using this
    refine Real.le_sqrt_of_sq_le (h3.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans h4) h5))
  · rw [← e]; exact IP_nonneg s hr _

end form
end Board
