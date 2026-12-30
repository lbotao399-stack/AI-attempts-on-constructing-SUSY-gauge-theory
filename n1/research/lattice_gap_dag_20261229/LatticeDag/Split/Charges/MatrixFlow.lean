import Mathlib

/-! # A finite linear flow has no logarithm that tends to zero

`F` solves `r F' = M F + O(r^γ)` near `r = 0`, in a finite-dimensional space. If a component of `F` times `(log r)²` has a limit, the limit is zero (`no_log`).
Nothing is assumed about the eigenvalues of `M` or about the other components, and the error only needs a bound.

Proof. Going from `r` to `r/e` is a fixed matrix `A` up to `O(r^γ)`. By Cayley-Hamilton the values of the component at `e^{-m}` satisfy a linear recurrence with constant coefficients up to `O(e^{-γm})`.
A sequence that tends to zero and satisfies such a recurrence is exponentially small: remove the roots `z` of the polynomial one by one, summing upwards if `|z| < 1` and from infinity if `|z| ≥ 1`. -/

noncomputable section
open Filter Topology Polynomial

namespace LatticeDag.Flow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Exponentially small sequences. -/
def Small (a : ℕ → V) : Prop := ∃ C σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ m, ‖a m‖ ≤ C * σ ^ m

omit [NormedSpace ℂ V] in
theorem Small.nonneg {a : ℕ → V} {C σ : ℝ} (h : ∀ m, ‖a m‖ ≤ C * σ ^ m) : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)

omit [NormedSpace ℂ V] in
theorem Small.congr {a b : ℕ → V} (h : Small a) (e : ∀ m, a m = b m) : Small b := by rwa [← funext e]

omit [NormedSpace ℂ V] in
theorem Small.add {a b : ℕ → V} (ha : Small a) (hb : Small b) : Small fun m => a m + b m := by
  obtain ⟨C, σ, s0, s1, h⟩ := ha
  obtain ⟨D, τ, t0, t1, k⟩ := hb
  have C0 := Small.nonneg h
  have D0 := Small.nonneg k
  refine ⟨C + D, max σ τ, lt_max_of_lt_left s0, max_lt s1 t1, fun m => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((h m).trans (by gcongr; exact le_max_left _ _)) ((k m).trans (by gcongr; exact le_max_right _ _))

theorem Small.map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {a : ℕ → V} (ha : Small a) (A : V →L[ℂ] W) : Small fun m => A (a m) := by
  obtain ⟨C, σ, s0, s1, h⟩ := ha
  refine ⟨‖A‖ * C, σ, s0, s1, fun m => (A.le_opNorm _).trans ?_⟩
  rw [mul_assoc]; gcongr; exact h m

omit [NormedSpace ℂ V] in
theorem Small.shift {a : ℕ → V} (ha : Small a) (k : ℕ) : Small fun m => a (m + k) := by
  obtain ⟨C, σ, s0, s1, h⟩ := ha
  exact ⟨C * σ ^ k, σ, s0, s1, fun m => (h _).trans (by rw [pow_add]; apply le_of_eq; ring)⟩

omit [NormedSpace ℂ V] in
theorem small_zero : Small fun _ => (0 : V) := ⟨0, 1 / 2, by norm_num, by norm_num, by simp⟩

omit [NormedSpace ℂ V] in
theorem Small.sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → V} (h : ∀ i ∈ s, Small (a i)) : Small fun m => ∑ i ∈ s, a i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- One root of the recurrence. -/
theorem small_of_step {a : ℕ → ℂ} (z : ℂ) (ha : Tendsto a atTop (𝓝 0)) (h : Small fun m => a (m + 1) - z * a m) : Small a := by
  obtain ⟨C, σ, s0, s1, h⟩ := h
  have C0 := Small.nonneg h
  by_cases hz : ‖z‖ < 1
  · -- summing upwards, with a rate above `|z|` and `σ`
    obtain ⟨τ, h1, t1⟩ := exists_between (max_lt hz s1)
    have hzt := (le_max_left _ _).trans_lt h1
    have hst := (le_max_right _ _).trans_lt h1
    have t0 : 0 < τ := s0.trans hst
    have d : 0 < τ - ‖z‖ := sub_pos.2 hzt
    refine ⟨‖a 0‖ + C / (τ - ‖z‖), τ, t0, t1, fun m => ?_⟩
    induction m with
    | zero => simp only [pow_zero, mul_one]; linarith [div_nonneg C0 d.le]
    | succ m ih =>
      have e : a (m + 1) = z * a m + (a (m + 1) - z * a m) := by ring
      have p : C * σ ^ m ≤ C * τ ^ m := by gcongr
      have q : C / (τ - ‖z‖) * (τ - ‖z‖) = C := div_mul_cancel₀ _ d.ne'
      rw [e]
      calc _ ≤ ‖z‖ * ‖a m‖ + C * τ ^ m := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((h m).trans p))
        _ ≤ ‖z‖ * ((‖a 0‖ + C / (τ - ‖z‖)) * τ ^ m) + C * τ ^ m := by gcongr
        _ ≤ (‖a 0‖ + C / (τ - ‖z‖)) * τ ^ (m + 1) := by
          rw [pow_succ]
          have : (‖a 0‖ + C / (τ - ‖z‖)) * (τ ^ m * τ) - (‖z‖ * ((‖a 0‖ + C / (τ - ‖z‖)) * τ ^ m) + C * τ ^ m) = ‖a 0‖ * (τ - ‖z‖) * τ ^ m := by
            linear_combination τ ^ m * q
          have : 0 ≤ ‖a 0‖ * (τ - ‖z‖) * τ ^ m := by positivity
          linarith
  · -- summing from infinity
    have hz := not_lt.1 hz
    have one (m) : ‖a m‖ ≤ ‖a (m + 1)‖ + C * σ ^ m := by
      have e : z * a m = a (m + 1) - (a (m + 1) - z * a m) := by ring
      calc ‖a m‖ ≤ ‖z‖ * ‖a m‖ := le_mul_of_one_le_left (norm_nonneg _) hz
        _ = ‖z * a m‖ := (norm_mul _ _).symm
        _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (by gcongr; exact h m)
    have d : 0 < 1 - σ := sub_pos.2 s1
    have q : C / (1 - σ) * (1 - σ) = C := div_mul_cancel₀ _ d.ne'
    have many (m k) : ‖a m‖ ≤ ‖a (m + k)‖ + C / (1 - σ) * (σ ^ m - σ ^ (m + k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := one (m + k)
        have e : C / (1 - σ) * (σ ^ m - σ ^ (m + (k + 1))) = C / (1 - σ) * (σ ^ m - σ ^ (m + k)) + C * σ ^ (m + k) := by
          rw [← add_assoc, pow_succ]; linear_combination σ ^ (m + k) * q
        rw [e, ← add_assoc m k 1]; linarith
    refine ⟨C / (1 - σ), σ, s0, s1, fun m => ?_⟩
    have t : Tendsto (fun k => ‖a (m + k)‖ + C / (1 - σ) * σ ^ m) atTop (𝓝 (0 + C / (1 - σ) * σ ^ m)) := by
      refine Tendsto.add_const _ ?_
      have := (ha.comp (tendsto_add_atTop_nat m)).norm
      simpa [Function.comp_def, add_comm] using this
    rw [zero_add] at t
    refine ge_of_tendsto' t fun k => (many m k).trans ?_
    have : 0 ≤ C / (1 - σ) * σ ^ (m + k) := by positivity
    linarith [mul_sub (C / (1 - σ)) (σ ^ m) (σ ^ (m + k))]

/-- The shift of sequences. -/
def S : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ (· + 1)

theorem S_pow (k : ℕ) (a : ℕ → ℂ) (m : ℕ) : (S ^ k) a m = a (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; change (S ^ k) a (m + 1) = _; rw [ih]; congr 1; ring

/-- **A recurrence with constant coefficients.** -/
theorem small_of_roots (s : Multiset ℂ) : ∀ a : ℕ → ℂ, Tendsto a atTop (𝓝 0) → Small (aeval S (s.map fun z => X - C z).prod a) → Small a := by
  induction s using Multiset.induction_on with
  | empty => intro a _ h; simpa using h
  | cons z s ih =>
    intro a ha h
    have e (m) : (S - algebraMap ℂ _ z) a m = a (m + 1) - z * a m := by
      rw [LinearMap.sub_apply, Pi.sub_apply, Module.algebraMap_end_apply]; rfl
    refine small_of_step z ha ?_
    have : Small ((S - algebraMap ℂ _ z) a) := by
      refine ih _ ?_ ?_
      · have : Tendsto (fun m => a (m + 1) - z * a m) atTop (𝓝 (0 - z * 0)) := (ha.comp (tendsto_add_atTop_nat 1)).sub (ha.const_mul z)
        rw [mul_zero, sub_zero] at this
        exact this.congr fun m => (e m).symm
      · rwa [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C] at h
    exact (funext e : (S - algebraMap ℂ _ z) a = _) ▸ this

theorem aeval_S (p : ℂ[X]) (a : ℕ → ℂ) (m : ℕ) : aeval S p a m = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * a (m + k) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, Pi.smul_apply, S_pow, smul_eq_mul]

theorem small_pow (A : V →L[ℂ] V) {F : ℕ → V} (h : Small fun m => F (m + 1) - A (F m)) (k : ℕ) : Small fun m => F (m + k) - (A ^ k) (F m) := by
  induction k with
  | zero => exact small_zero.congr fun m => by simp
  | succ k ih =>
    refine ((h.shift k).add (ih.map A)).congr fun m => ?_
    rw [pow_succ', ContinuousLinearMap.mul_apply, map_sub, sub_add_sub_cancel]
    rfl

theorem exists_monic [FiniteDimensional ℂ V] (A : V →L[ℂ] V) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ v : V, ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (A ^ k) v = 0 := by
  let B : Module.End ℂ V := A
  refine ⟨B.charpoly, B.charpoly_monic, fun v => ?_⟩
  have h := LinearMap.congr_fun B.aeval_self_charpoly v
  rw [aeval_eq_sum_range, LinearMap.sum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  have e (k : ℕ) (v : V) : (A ^ k) v = (B ^ k) v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]; rfl
  rw [e, LinearMap.smul_apply]

/-- **A component of a finite linear recurrence with a small error**: if it tends to zero, it is exponentially small. -/
theorem small_component [FiniteDimensional ℂ V] (A : V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ) {F : ℕ → V} (h : Small fun m => F (m + 1) - A (F m))
    (t : Tendsto (fun m => ℓ (F m)) atTop (𝓝 0)) : Small fun m => ℓ (F m) := by
  obtain ⟨p, mon, zero⟩ := exists_monic A
  have roots : (p.roots.map fun z => X - C z).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon (splits_iff_card_roots.1 (IsAlgClosed.splits p))
  refine small_of_roots p.roots _ t ?_
  rw [roots]
  refine (Small.sum (Finset.range (p.natDegree + 1)) fun k _ => (small_pow A h k).map (p.coeff k • ℓ)).congr fun m => ?_
  have z := congrArg ℓ (zero (F m))
  rw [map_sum, map_zero] at z
  rw [aeval_S, ← sub_zero (∑ k ∈ _, p.coeff k * _), ← z, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [ContinuousLinearMap.smul_apply, map_sub, smul_sub, map_smul, smul_eq_mul]

/-- `exp (-s M)`, by its properties. -/
theorem exists_kernel [CompleteSpace V] (M : V →L[ℂ] V) : ∃ (Φ : ℝ → V →L[ℂ] V) (K : ℝ), 0 ≤ K ∧ Φ 0 = 1 ∧ (∀ s, HasDerivAt Φ (Φ s * -M) s) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Φ s‖ ≤ K := by
  have d (s : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • -M)) (NormedSpace.exp ℝ (s • -M) * -M) s := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-M) s
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (f := fun u : ℝ => NormedSpace.exp ℝ (u • -M))
    fun s _ => (d s).continuousAt.continuousWithinAt
  exact ⟨_, K, (norm_nonneg _).trans (hK 0 (by simp)), by rw [zero_smul, NormedSpace.exp_zero], d, hK⟩

/-- One step of the flow: from `t` to `t - 1` it is a fixed matrix, up to the size of the error. -/
theorem exists_step [CompleteSpace V] (M : V →L[ℂ] V) : ∃ (A : V →L[ℂ] V) (K : ℝ), 0 ≤ K ∧ ∀ (G E : ℝ → V) (t δ : ℝ),
    (∀ s ≤ t, HasDerivAt G (M (G s) + E s) s) → (∀ s ≤ t, ‖E s‖ ≤ δ) → ‖G (t - 1) - A (G t)‖ ≤ K * δ := by
  obtain ⟨Φ, K, K0, one, dΦ, bΦ⟩ := exists_kernel M
  refine ⟨Φ 1, K, K0, fun G E t δ hG hE => ?_⟩
  have sh (s : ℝ) : HasDerivAt (fun s => Φ (s - (t - 1))) (Φ (s - (t - 1)) * -M) s := (dΦ _).comp_sub_const s (t - 1)
  have dH (s) (hs : s ≤ t) : HasDerivAt (fun s => Φ (s - (t - 1)) (G s)) (Φ (s - (t - 1)) (E s)) s := by
    have a := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (sh s)
    refine (a.clm_apply (hG s hs)).congr_deriv ?_
    change (Φ (s - (t - 1)) * -M) (G s) + Φ (s - (t - 1)) (M (G s) + E s) = _
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, map_neg, map_add]; abel
  have key := (convex_Icc (t - 1) t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Φ (s - (t - 1)) (G s)) (C := K * δ)
    (fun s hs => (dH s hs.2).hasDerivWithinAt)
    (fun s hs => ((Φ _).le_opNorm _).trans
      (mul_le_mul (bΦ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hE s hs.2) (norm_nonneg _) K0))
    (Set.right_mem_Icc.2 (by linarith)) (Set.left_mem_Icc.2 (by linarith))
  have e1 : t - 1 - (t - 1) = 0 := sub_self _
  have e2 : t - (t - 1) = 1 := by ring
  have e3 : ‖t - 1 - t‖ = 1 := by rw [show t - 1 - t = -1 by ring]; simp
  beta_reduce at key
  rwa [e1, e2, e3, one, ContinuousLinearMap.one_apply, mul_one] at key

/-- **No logarithm.** -/
theorem no_log [FiniteDimensional ℂ V] (M : V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ) {F E : ℝ → V} {γ C : ℝ} {b : ℂ} (γ0 : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ) (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    (h : Tendsto (fun r : ℝ => (((Real.log r) ^ 2 : ℝ) : ℂ) * ℓ (F r)) (𝓝[>] 0) (𝓝 b)) : b = 0 := by
  haveI := FiniteDimensional.complete ℂ V
  obtain ⟨R, R0, hR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hE.and hF)
  have R0 : (0 : ℝ) < R := R0
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-Real.log R) 0)
  have N0 : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have inR {s : ℝ} (hs : s ≤ -N) : Real.exp s ∈ Set.Ioo 0 R := ⟨Real.exp_pos _, by
    rw [← Real.exp_log R0]; exact Real.exp_lt_exp.2 (by linarith [le_max_left (-Real.log R) 0])⟩
  have C0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hR (inR le_rfl)).1
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  let G (s : ℝ) : V := F (Real.exp s)
  have hG (s : ℝ) (hs : s ≤ -N) : HasDerivAt G (M (G s) + E (Real.exp s)) s := by
    have := (hR (inR hs)).2.scomp s (Real.hasDerivAt_exp s)
    refine this.congr_deriv ?_
    rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos s).ne', one_smul]
  have bE (s : ℝ) (hs : s ≤ -N) : ‖E (Real.exp s)‖ ≤ C * Real.exp (γ * s) := by
    have := (hR (inR hs)).1
    rwa [← Real.exp_mul, mul_comm s γ] at this
  obtain ⟨A, K, K0, stp⟩ := exists_step M
  -- the points `e^{-(N+m)}`
  let p (m : ℕ) : ℝ := -(N + m)
  have pN (m : ℕ) : p m ≤ -N := by simp only [p]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have pt : Tendsto (fun m => Real.exp (p m)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp ?_, Eventually.of_forall fun m => Real.exp_pos _⟩
    exact tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have rec : Small fun m => G (p (m + 1)) - A (G (p m)) := by
    refine ⟨K * C, Real.exp (-γ), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), fun m => ?_⟩
    have := stp G (fun s => E (Real.exp s)) (p m) (C * Real.exp (γ * p m)) (fun s hs => hG s (hs.trans (pN m)))
      (fun s hs => (bE s (hs.trans (pN m))).trans (by gcongr))
    have e : p (m + 1) = p m - 1 := by simp only [p]; push_cast; ring
    beta_reduce
    rw [e]
    refine this.trans ?_
    rw [← Real.exp_nat_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg K0 C0)
    simp only [p]
    nlinarith [mul_pos γ0 N0]
  have lim : Tendsto (fun m : ℕ => (((p m) ^ 2 : ℝ) : ℂ) * ℓ (G (p m))) atTop (𝓝 b) := by
    simpa [Function.comp_def] using h.comp pt
  have inv : Tendsto (fun m : ℕ => ((((p m) ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun m => (p m) ^ 2) atTop atTop := by
      have : Tendsto (fun m : ℕ => (N : ℝ) + m) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      exact ((tendsto_pow_atTop two_ne_zero).comp this).congr fun m => (neg_sq _).symm
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp this)
    rwa [Complex.ofReal_zero] at this
  have p0 (m : ℕ) : (p m) ^ 2 ≠ 0 := pow_ne_zero 2 (by have := pN m; linarith)
  have t0 : Tendsto (fun m => ℓ (G (p m))) atTop (𝓝 0) := by
    have := inv.mul lim
    rw [zero_mul] at this
    refine this.congr fun m => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (p0 m), Complex.ofReal_one, one_mul]
  obtain ⟨L, σ, s0, s1, hs⟩ := small_component A ℓ rec t0
  -- a square is smaller than an exponential
  refine tendsto_nhds_unique lim (squeeze_zero_norm (a := fun m : ℕ => L * ((N + m : ℝ) ^ 2 * σ ^ m)) (fun m => ?_) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have := mul_le_mul_of_nonneg_left (hs m) (sq_nonneg (p m))
    refine this.trans (le_of_eq ?_)
    simp only [p]; ring
  · have q (k : ℕ) : Tendsto (fun m : ℕ => (m : ℝ) ^ k * σ ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_pos s0])
    have := (((q 0).const_mul ((N : ℝ) ^ 2)).add (((q 1).const_mul (2 * N : ℝ)).add (q 2))).const_mul L
    simp only [mul_zero, add_zero] at this
    exact this.congr fun m => by ring

end LatticeDag.Flow
