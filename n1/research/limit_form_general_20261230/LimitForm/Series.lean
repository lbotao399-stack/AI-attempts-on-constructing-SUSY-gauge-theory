import LimitForm.Energy
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Series of smooth vectors, and bounded families of forms

`mem_smooth`: a series of smooth vectors that converges in every energy norm has a smooth sum. `family_bound`: if forms `⟨w, A_j v⟩`, each with an energy
bound, are bounded in `j` for all `w` and `v`, then one energy bound holds for all `j`. Otherwise there are vectors `w_M`, `v_M` with
`‖(1+H)^M w_M‖ = ‖(1+H)^M v_M‖ = 2^{-M}` and `|⟨w_M, A_j v_M⟩| > M` for some `j`. All series `Σ c_M w_M` with bounded coefficients are smooth, so the
principle of uniform boundedness on the Banach space of bounded sequences, used once in each variable, gives a contradiction. -/

noncomputable section

open scoped ContDiff InnerProductSpace Topology BoundedContinuousFunction
open Filter Complex GoT GoT.PoincareRep

namespace LimitForm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}

theorem mem_smooth (sp : U.SpectrumIn forwardCone) (w : ℕ → U.smooth) (h : ∀ k, Summable fun n => ‖(U.energy k (w n) : H)‖) :
    ∑' n, (w n : H) ∈ U.smooth := by
  have h0 : Summable fun n => (w n : H) := Summable.of_norm (by simpa only [Point.energy_zero] using h 0)
  change ContDiff ℝ ∞ fun x => U.trans x (∑' n, (w n : H))
  have e (x : E4) : U.trans x (∑' n, (w n : H)) = ∑' n, U.trans x (w n : H) :=
    (U.trans x).toContinuousLinearEquiv.toContinuousLinearMap.map_tsum h0
  simp only [e]
  choose K N _ hK using fun k => orbit_bound sp (U := U) k
  exact contDiff_tsum (v := fun k n => K k * ‖(U.energy (N k) (w n) : H)‖) (fun n => (w n).2) (fun k _ => (h (N k)).mul_left _)
    fun k n x _ => hK k (w n) x

/-- The energy norm of a sum is at most the sum of the energy norms. -/
theorem energy_sum (sp : U.SpectrumIn forwardCone) (w : ℕ → U.smooth) (h : ∀ k, Summable fun n => ‖(U.energy k (w n) : H)‖) (k : ℕ) :
    ‖(U.energy k ⟨∑' n, (w n : H), mem_smooth sp w h⟩ : H)‖ ≤ ∑' n, ‖(U.energy k (w n) : H)‖ := by
  set s : U.smooth := ⟨∑' n, (w n : H), mem_smooth sp w h⟩ with hs
  have h0 : Summable fun n => (w n : H) := Summable.of_norm (by simpa only [Point.energy_zero] using h 0)
  have e (u : U.smooth) : ⟪(u : H), (U.energy k s : H)⟫_ℂ = ∑' n, ⟪(u : H), (U.energy k (w n) : H)⟫_ℂ := by
    rw [energy_symm]
    refine ((innerSL ℂ (U.energy k u : H)).map_tsum h0).trans (tsum_congr fun n => ?_)
    exact (energy_symm k (w n) u).symm
  have b (n : ℕ) : ‖⟪(U.energy k s : H), (U.energy k (w n) : H)⟫_ℂ‖ ≤ ‖(U.energy k s : H)‖ * ‖(U.energy k (w n) : H)‖ := norm_inner_le_norm _ _
  have sm := (h k).mul_left ‖(U.energy k s : H)‖
  have i := e (U.energy k s)
  have t : ‖(U.energy k s : H)‖ * ‖(U.energy k s : H)‖ ≤ ‖(U.energy k s : H)‖ * ∑' n, ‖(U.energy k (w n) : H)‖ := by
    have q := congrArg norm i
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at q
    rw [q, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (sm.of_nonneg_of_le (fun _ => norm_nonneg _) b)).trans
      ((sm.of_nonneg_of_le (fun _ => norm_nonneg _) b).tsum_le_tsum b sm)
  rcases (norm_nonneg (U.energy k s : H)).eq_or_lt with z | z
  · rw [← z]; exact tsum_nonneg fun n => norm_nonneg _
  · exact le_of_mul_le_mul_left t z

/-- Rapidly decreasing vectors. -/
def Rapid (w : ℕ → U.smooth) : Prop := ∀ k, Summable fun n => ‖(U.energy k (w n) : H)‖

omit [CompleteSpace H] in
theorem Rapid.coef {w : ℕ → U.smooth} (h : Rapid w) (c : ℕ →ᵇ ℂ) : Rapid fun n => c n • w n := fun k =>
  ((h k).mul_left ‖c‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [map_smul, Submodule.coe_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm n) (norm_nonneg _)

/-- The sum with bounded coefficients. -/
def sum (sp : U.SpectrumIn forwardCone) {w : ℕ → U.smooth} (h : Rapid w) : (ℕ →ᵇ ℂ) →ₗ[ℂ] U.smooth where
  toFun c := ⟨∑' n, ((c n • w n : U.smooth) : H), mem_smooth sp _ (h.coef c)⟩
  map_add' c c' := Subtype.ext <| by
    have s (c : ℕ →ᵇ ℂ) : Summable fun n => ((c n • w n : U.smooth) : H) :=
      Summable.of_norm (by simpa only [Point.energy_zero] using h.coef c 0)
    rw [Submodule.coe_add, ← (s c).tsum_add (s c')]
    exact tsum_congr fun n => by rw [BoundedContinuousFunction.add_apply, add_smul, Submodule.coe_add]
  map_smul' a c := Subtype.ext <| by
    rw [RingHom.id_apply, Submodule.coe_smul, ← tsum_const_smul'']
    exact tsum_congr fun n => by rw [BoundedContinuousFunction.smul_apply, smul_assoc, Submodule.coe_smul]

theorem sum_bound (sp : U.SpectrumIn forwardCone) {w : ℕ → U.smooth} (h : Rapid w) (k : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ c, ‖(U.energy k (sum sp h c) : H)‖ ≤ K * ‖c‖ := by
  refine ⟨∑' n, ‖(U.energy k (w n) : H)‖, tsum_nonneg fun n => norm_nonneg _, fun c => ?_⟩
  refine (energy_sum sp _ (h.coef c) k).trans ?_
  rw [mul_comm, ← tsum_mul_left]
  refine (h.coef c k).tsum_le_tsum (fun n => ?_) ((h k).mul_left _)
  rw [map_smul, Submodule.coe_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm n) (norm_nonneg _)

/-- The unit sequences. -/
def unit (M : ℕ) : ℕ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => if n = M then 1 else 0) 1 fun n => by
  beta_reduce; split_ifs <;> simp

theorem unit_norm (M : ℕ) : ‖unit M‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun n => by
  change ‖if n = M then (1 : ℂ) else 0‖ ≤ 1
  split_ifs <;> simp

theorem sum_unit (sp : U.SpectrumIn forwardCone) {w : ℕ → U.smooth} (h : Rapid w) (M : ℕ) : sum sp h (unit M) = w M := by
  refine Subtype.ext ((tsum_eq_single M fun n hn => ?_).trans ?_)
  · change (((if n = M then (1 : ℂ) else 0) • w n : U.smooth) : H) = 0
    rw [if_neg hn, zero_smul]; rfl
  · change (((if M = M then (1 : ℂ) else 0) • w M : U.smooth) : H) = w M
    rw [if_pos rfl, one_smul]

/-- Uniform boundedness for forms on rapidly decreasing vectors. -/
theorem rapid_bound (sp : U.SpectrumIn forwardCone) (A : ℕ → Module.End ℂ U.smooth)
    (hA : ∀ j, ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(A j v : H)‖ ≤ C * ‖(U.energy M v : H)‖)
    (hb : ∀ w v : U.smooth, ∃ C, ∀ j, ‖⟪(w : H), (A j v : H)⟫_ℂ‖ ≤ C) {w v : ℕ → U.smooth} (hw : Rapid w) (hv : Rapid v) :
    ∃ C, ∀ j M, ‖⟪(w M : H), (A j (v M) : H)⟫_ℂ‖ ≤ C := by
  obtain ⟨Kw, Kw0, bw⟩ := sum_bound sp hw 0
  simp only [Point.energy_zero] at bw
  -- the first variable
  have one (e : ℕ →ᵇ ℂ) : ∃ C, ∀ j c, ‖⟪(sum sp hw c : H), (A j (sum sp hv e) : H)⟫_ℂ‖ ≤ C * ‖c‖ := by
    let f : ℕ → (ℕ →ᵇ ℂ) →L[ℂ] ℂ := fun j => LinearMap.mkContinuous
      ((innerSL ℂ (A j (sum sp hv e) : H)).toLinearMap ∘ₗ U.smooth.subtype ∘ₗ sum sp hw) (‖(A j (sum sp hv e) : H)‖ * Kw) fun c => by
        rw [mul_assoc]
        exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left (bw c) (norm_nonneg _))
    obtain ⟨C, hC⟩ := banach_steinhaus (g := f) fun c => by
      obtain ⟨C, h⟩ := hb (sum sp hw c) (sum sp hv e)
      exact ⟨C, fun j => (norm_inner_symm (𝕜 := ℂ) _ _).trans_le (h j)⟩
    exact ⟨C, fun j c => (norm_inner_symm (𝕜 := ℂ) _ _).trans_le ((f j).le_of_opNorm_le (hC j) c)⟩
  -- the second variable
  let I := ℕ × {c : ℕ →ᵇ ℂ // ‖c‖ ≤ 1}
  have cont (i : I) : ∃ K, ∀ e, ‖⟪(sum sp hw i.2 : H), (A i.1 (sum sp hv e) : H)⟫_ℂ‖ ≤ K * ‖e‖ := by
    obtain ⟨C, M, h⟩ := hA i.1
    obtain ⟨K, K0, b⟩ := sum_bound sp hv M
    refine ⟨‖(sum sp hw i.2 : H)‖ * (|C| * K), fun e => (norm_inner_le_norm _ _).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h _).trans ?_) (norm_nonneg _)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (b e) (abs_nonneg C))
  choose K hK using cont
  let g : I → (ℕ →ᵇ ℂ) →L[ℂ] ℂ := fun i => LinearMap.mkContinuous
    ((innerSL ℂ (sum sp hw i.2 : H)).toLinearMap ∘ₗ U.smooth.subtype ∘ₗ A i.1 ∘ₗ sum sp hv) (K i) (hK i)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun e => by
    obtain ⟨C, h⟩ := one e
    refine ⟨|C|, fun i => (h i.1 i.2).trans ?_⟩
    calc C * ‖i.2.1‖ ≤ |C| * ‖i.2.1‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left i.2.2 (abs_nonneg C)
      _ = |C| := mul_one _
  refine ⟨|C|, fun j M => ?_⟩
  have t := (g (j, ⟨unit M, unit_norm M⟩)).le_of_opNorm_le ((hC _).trans (le_abs_self C)) (unit M)
  change ‖⟪(sum sp hw (unit M) : H), (A j (sum sp hv (unit M)) : H)⟫_ℂ‖ ≤ _ at t
  rw [sum_unit, sum_unit] at t
  exact t.trans ((mul_le_mul_of_nonneg_left (unit_norm M) (abs_nonneg C)).trans (mul_one _).le)

/-- Vectors with `‖(1+H)^M w_M‖ ≤ 2^{-M}` are rapidly decreasing. -/
theorem rapid_of (sp : U.SpectrumIn forwardCone) {w : ℕ → U.smooth} (h : ∀ M, ‖(U.energy M (w M) : H)‖ ≤ (1 / 2) ^ M) : Rapid w := fun k =>
  Summable.of_norm_bounded_eventually_nat _ (summable_geometric_two) (by
    filter_upwards [eventually_ge_atTop k] with M hM
    rw [norm_norm]
    exact (energy_mono sp hM (w M)).trans (h M))

/-- **One energy bound for the whole family.** -/
theorem family_bound (sp : U.SpectrumIn forwardCone) (A : ℕ → Module.End ℂ U.smooth)
    (hA : ∀ j, ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(A j v : H)‖ ≤ C * ‖(U.energy M v : H)‖)
    (hb : ∀ w v : U.smooth, ∃ C, ∀ j, ‖⟪(w : H), (A j v : H)⟫_ℂ‖ ≤ C) :
    ∃ (C : ℝ) (M : ℕ), ∀ (j : ℕ) (w v : U.smooth), ‖⟪(w : H), (A j v : H)⟫_ℂ‖ ≤ C * ‖(U.energy M w : H)‖ * ‖(U.energy M v : H)‖ := by
  by_contra no
  push_neg at no
  have pick (M : ℕ) : ∃ j, ∃ w v : U.smooth, ‖(U.energy M w : H)‖ ≤ (1 / 2) ^ M ∧ ‖(U.energy M v : H)‖ ≤ (1 / 2) ^ M ∧
      (M : ℝ) < ‖⟪(w : H), (A j v : H)⟫_ℂ‖ := by
    obtain ⟨j, w, v, h⟩ := no (M * (2 ^ M * 2 ^ M)) M
    set a := ‖(U.energy M w : H)‖ with ha
    set b := ‖(U.energy M v : H)‖ with hb
    have pos : 0 < ‖⟪(w : H), (A j v : H)⟫_ℂ‖ := lt_of_le_of_lt (by positivity) h
    have small (u : U.smooth) : ‖(u : H)‖ ≤ ‖(U.energy M u : H)‖ := by
      have := energy_mono sp (Nat.zero_le M) u
      rwa [Point.energy_zero] at this
    have a0 : 0 < a := by
      refine lt_of_le_of_ne (norm_nonneg _) fun z => ?_
      have : (w : H) = 0 := norm_le_zero_iff.1 ((small w).trans z.symm.le)
      rw [this, inner_zero_left, norm_zero] at pos
      exact lt_irrefl _ pos
    have b0 : 0 < b := by
      refine lt_of_le_of_ne (norm_nonneg _) fun z => ?_
      have : v = 0 := Subtype.ext (norm_le_zero_iff.1 ((small v).trans z.symm.le))
      rw [this, map_zero, Submodule.coe_zero, inner_zero_right, norm_zero] at pos
      exact lt_irrefl _ pos
    let s : ℝ := (1 / 2) ^ M / a
    let t : ℝ := (1 / 2) ^ M / b
    have s0 : 0 < s := by positivity
    have t0 : 0 < t := by positivity
    have n (r : ℝ) (hr : 0 < r) : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨j, (s : ℂ) • w, (t : ℂ) • v, ?_, ?_, ?_⟩
    · rw [map_smul, Submodule.coe_smul, norm_smul, n s s0, ← ha, div_mul_cancel₀ _ a0.ne']
    · rw [map_smul, Submodule.coe_smul, norm_smul, n t t0, ← hb, div_mul_cancel₀ _ b0.ne']
    · rw [map_smul, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, n s s0, n t t0]
      calc (M : ℝ) = s * (t * (M * (2 ^ M * 2 ^ M) * a * b)) := by
            simp only [s, t, one_div, inv_pow]; field_simp; ring
        _ < _ := by gcongr
  choose j w v h1 h2 h3 using pick
  obtain ⟨C, hC⟩ := rapid_bound sp A hA hb (rapid_of sp h1) (rapid_of sp h2)
  obtain ⟨M, hM⟩ := exists_nat_ge C
  exact absurd (hC (j M) M) (not_le.2 (lt_of_le_of_lt hM (h3 M)))

/-- A pointwise limit of such forms has an energy bound. -/
theorem limit_bound (sp : U.SpectrumIn forwardCone) (A : ℕ → Module.End ℂ U.smooth) (r : U.smooth → U.smooth → ℂ)
    (hA : ∀ j, ∃ (C : ℝ) (M : ℕ), ∀ v, ‖(A j v : H)‖ ≤ C * ‖(U.energy M v : H)‖)
    (lim : ∀ w v : U.smooth, Tendsto (fun j => ⟪(w : H), (A j v : H)⟫_ℂ) atTop (𝓝 (r w v))) :
    ∃ (C : ℝ) (M : ℕ), ∀ w v, ‖r w v‖ ≤ C * ‖(U.energy M w : H)‖ * ‖(U.energy M v : H)‖ := by
  obtain ⟨C, M, h⟩ := family_bound sp A hA fun w v => by
    obtain ⟨C, hC⟩ := (lim w v).norm.bddAbove_range
    exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
  exact ⟨C, M, fun w v => le_of_tendsto' (lim w v).norm fun j => h j w v⟩

end LimitForm
