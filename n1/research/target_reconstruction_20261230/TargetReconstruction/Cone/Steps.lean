import TargetReconstruction.Cone.Nodes

/-! # Small steps for the cone from the flux -/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## Small steps -/

theorem plate_smooth {η : ℝ → ℝ} {g : (Fin 3 → ℝ) → ℝ} (hη : TimeBump η) (hg : Bump g) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (plate η t g) ∧ HasCompactSupport (plate η t g) ∧ ∀ x ∈ tsupport (plate η t g), x 3 / t ∈ tsupport η ∧ (fun i : Fin 3 => x i.castSucc) ∈ tsupport g := by
  have c3 : ContDiff ℝ ∞ fun x : Space => x 3 / t := by fun_prop
  have cs : ContDiff ℝ ∞ fun x : Space => fun i : Fin 3 => x i.castSucc := by fun_prop
  have hs : ∀ x ∈ tsupport (plate η t g), x 3 / t ∈ tsupport η ∧ (fun i : Fin 3 => x i.castSucc) ∈ tsupport g := by
    have hc : IsClosed {x : Space | x 3 / t ∈ tsupport η ∧ (fun i : Fin 3 => x i.castSucc) ∈ tsupport g} :=
      ((isClosed_tsupport η).preimage c3.continuous).inter ((isClosed_tsupport g).preimage cs.continuous)
    refine fun x hx => closure_minimal (fun y hy => ?_) hc hx
    simp only [Function.mem_support, plate, ne_eq, ofReal_eq_zero, mul_eq_zero, not_or] at hy
    exact ⟨subset_tsupport _ hy.1.2, subset_tsupport _ hy.2⟩
  refine ⟨?_, ?_, hs⟩
  · exact ofRealCLM.contDiff.comp (((contDiff_const.mul (hη.1.1.comp c3))).mul (hg.1.comp cs))
  · obtain ⟨a, ha⟩ := hη.1.2.isCompact.isBounded.subset_closedBall 0
    obtain ⟨b, hb⟩ := hg.2.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact (K := (WithLp.toLp 2) '' Metric.closedBall (0 : Fin 4 → ℝ) (max (|a| * t) |b|))
      ((isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)) fun x hx => ⟨x.ofLp, ?_, rfl⟩
    obtain ⟨h1, h2⟩ := hs x (subset_tsupport _ hx)
    have h1 := ha h1
    have h2 := hb h2
    rw [mem_closedBall_zero_iff] at h1 h2 ⊢
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (abs_nonneg b))).2 fun i => ?_
    refine Fin.lastCases ?_ (fun l => ?_) i
    · refine le_max_of_le_left ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_le_iff₀ ht] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self a) ht.le)
    · exact le_max_of_le_right (((norm_le_pi_norm _ l).trans h2).trans (le_abs_self b))

theorem small_time {η : ℝ → ℝ} (hη : TimeBump η) {t s : ℝ} (ht : 0 < t) (h : s / t ∈ tsupport η) : |s| < t/4 := by
  have := hη.2 _ h
  rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht] at this
  linarith

theorem HeatLike.smul {B : ℝ → ℂ} {t : ℝ} (h : HeatLike B t) {c : ℝ} (hc : 0 ≤ c) : HeatLike (fun T => (c:ℂ) * B T) t := by
  obtain ⟨H, i1, i2, i3, X, F, h0, ha, hs, hB⟩ := h
  refine ⟨H, i1, i2, i3, X, fun j => ((√c : ℝ) : ℂ) • F j, h0, ha, hs, fun T hT => ?_⟩
  have : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = c := by rw [← ofReal_mul, Real.mul_self_sqrt hc]
  simp only [hB T hT, map_smul, inner_smul_left, inner_smul_right, conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, this]

omit [AddCommGroup V] [Module ℂ V] in
theorem bump_wide_slim {J : Fin 4 → V} {η : ℝ → ℝ} {b φ : (Fin 3 → ℝ) → ℝ} {R : ℕ} (hη : TimeBump η) (hw : Bump (wide b φ R)) {t : ℝ} (ht : 0 < t) (p : Unit) :
    Slim (t/4) (currentWord J η b φ R t p) := by
  obtain ⟨h1, h2, h3⟩ := plate_smooth hη hw ht
  refine ⟨fun e he => ?_, by simp [currentWord]⟩
  obtain rfl : e = _ := by simpa [currentWord] using he
  exact ⟨h1, h2, fun x hx => small_time hη ht (h3 x hx).1⟩

omit [AddCommGroup V] [Module ℂ V] in
theorem thin_slim {k : ℕ} {u : Fin k → V} {η g} (h : Profiles η g) {R : ℕ} {t : ℝ} (ht : 0 < t) (p : Fin 3 → Fin R) : Slim (t/4) (thinWord u η g R t p) := by
  have hb : ∀ i, Bump fun y : Fin 3 → ℝ => g i fun l => y l - (p l : ℕ) := fun i =>
    ⟨(h.1 i).2.1.comp (by fun_prop), (h.1 i).2.2.comp_homeomorph (Homeomorph.subRight fun l => ((p l : ℕ) : ℝ))⟩
  constructor
  · intro e he
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he
    obtain ⟨h1, h2, h3⟩ := plate_smooth (h.1 i).1 (hb i) ht
    exact ⟨h1, h2, fun x hx => small_time (h.1 i).1 ht (h3 x hx).1⟩
  · refine List.pairwise_ofFn.2 fun i j hij x hx y hy => ?_
    have := h.2.1 i j hij _ ((plate_smooth (h.1 i).1 (hb i) ht).2.2 x hx).1 _ ((plate_smooth (h.1 j).1 (hb j) ht).2.2 y hy).1
    exact (div_lt_div_iff_of_pos_right ht).1 this

theorem apart_refl {o : Ops V} {w : PWord V} (h : Apart w) : Apart (refl o w) := by
  have : places (refl o w) = ((places w).map flip).reverse := by simp [places, refl, List.map_reverse, Function.comp_def]
  rw [Apart, this, List.nodup_reverse]
  refine h.map fun x y hxy => ?_
  ext i
  have := congrArg (fun v : Space => v i) hxy
  by_cases hi : i = 3
  · subst hi
    simp [flip] at this
    linarith
  · simpa [flip, hi] using this

theorem ready_append {o : Ops V} {a b : PWord V} (ha : Ready a) (hb : Ready b) : Apart (refl o a ++ b) := by
  have h1 := apart_refl (o := o) ha.1
  rw [Apart, places, List.map_append, List.nodup_append]
  refine ⟨h1, hb.1, fun x hx y hy hxy => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
  have h3 := congrArg (fun v : Space => v 3) hxy
  have h4 := ha.2.1 q hq
  have h5 := hb.2.1 e' he'
  simp [flip] at h3
  linarith

theorem wardSum_ofFn {o : Ops V} {G : Points V} {D : V →ₗ[ℂ] V} {k : ℕ} (u : Fin k → V) (x : Fin k → Space) :
    wardSum o G D (List.ofFn fun i => (u i, x i)) = ∑ i, G k x fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n := by
  have : ∀ n (e : n = k), ∑ i : Fin n, G n (fun m => x (Fin.cast e m)) (fun m => if m < i then o.par (u (Fin.cast e m)) else if m = i then D (u (Fin.cast e m)) else u (Fin.cast e m)) =
      ∑ i, G k x fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n := by rintro _ rfl; rfl
  rw [← this _ (List.length_ofFn (f := fun i => (u i, x i)))]
  simp only [wardSum, List.get_ofFn]

theorem flip_axis {μ : Fin 4} (h : μ ≠ 3) (x : Space) : flip x μ = x μ := by simp [flip, h]

theorem past_flat (c : ℝ) : Past (Flat 0 c) := by
  intro l hl t _ x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  simp [hl y hy]

theorem past_short (m : ℕ) : Past (Short m) := fun l hl t _ => by simpa [Short] using hl

end
end TargetReconstruction.Cone
