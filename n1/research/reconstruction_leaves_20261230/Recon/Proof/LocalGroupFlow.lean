import Recon.Proof.LocalGroupJet
import Recon.Proof.Slab

/-! # `LocalGroup`: the unitary group of a symmetric family of jets

`Orb B` is the smallest space of jets that contains `B` and all small translations. Its jets are symmetric among each other, and each has a
positive radius of convergence. So every translation `Tr t` acts on it, with the group law. The first entries are dense, and `Tr t` is isometric,
so it gives a unitary group. -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate Nat
open Filter Complex

namespace Recon.Jet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

inductive Orb (B : Set (ℕ → H)) : (ℕ → H) → Prop
  | base {a} : a ∈ B → Orb B a
  | zero : Orb B 0
  | add {a b} : Orb B a → Orb B b → Orb B (a + b)
  | smul (c : ℂ) {a} : Orb B a → Orb B (c • a)
  | step {R h : ℝ} {a} : Orb B a → 0 ≤ R → An R a → |h| * R < 1 / 2 → Orb B (tau h a)

omit [InnerProductSpace ℂ H] in
theorem An.add {R : ℝ} {a b : ℕ → H} (ha : An R a) (hb : An R b) : An R (a + b) := fun r hr => by
  obtain ⟨C, hC⟩ := ha r hr
  obtain ⟨D, hD⟩ := hb r hr
  exact ⟨C + D, fun n => (norm_add_le _ _).trans ((add_le_add (hC n) (hD n)).trans (le_of_eq (by ring)))⟩

theorem An.smul {R : ℝ} {a : ℕ → H} (c : ℂ) (ha : An R a) : An R (c • a) := fun r hr => by
  obtain ⟨C, hC⟩ := ha r hr
  refine ⟨‖c‖ * C, fun n => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc, mul_assoc, ← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

theorem Cl.mono {R R' : ℝ} (h : R ≤ R') {a : ℕ → H} (c : Cl R a) : Cl R' a := ⟨c.nn.trans h, c.an.mono h, c.sy⟩

theorem big (R t : ℝ) : ∀ᶠ k : ℕ in atTop, |t| * R < 2 ^ k / 2 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop (|t| * R * 2)] with k hk
  linarith

variable [CompleteSpace H] {B : Set (ℕ → H)}

theorem Orb.symL {c : ℕ → H} (h : ∀ a ∈ B, Sym a c) {a : ℕ → H} (o : Orb B a) : Sym a c := by
  induction o with
  | base ha => exact h _ ha
  | zero => intro m n; simp
  | add _ _ h1 h2 => intro m n; simp only [Pi.add_apply, inner_add_left, h1 m n, h2 m n]
  | smul c _ h1 => intro m n; simp only [Pi.smul_apply, inner_smul_left, h1 m n]
  | step _ hR han hh ih => exact ih.tau hR han (by linarith)

theorem Orb.sym (hs : ∀ a ∈ B, ∀ b ∈ B, Sym a b) {a b : ℕ → H} (oa : Orb B a) (ob : Orb B b) : Sym a b :=
  oa.symL fun a' ha' => (ob.symL fun b' hb' => hs b' hb' a' ha').symm

theorem Orb.cl (hs : ∀ a ∈ B, ∀ b ∈ B, Sym a b) (hb : ∀ a ∈ B, ∃ R, 0 ≤ R ∧ An R a) {a : ℕ → H} (o : Orb B a) : ∃ R, Cl R a := by
  suffices ∃ R, 0 ≤ R ∧ An R a from let ⟨R, h0, h⟩ := this; ⟨R, h0, h, o.sym hs o⟩
  induction o with
  | base ha => exact hb _ ha
  | zero => exact ⟨0, le_rfl, fun r _ => ⟨0, fun n => by simp⟩⟩
  | add _ _ h1 h2 =>
    obtain ⟨R, r0, h1⟩ := h1
    obtain ⟨S, _, h2⟩ := h2
    exact ⟨max R S, r0.trans (le_max_left _ _), (h1.mono (le_max_left _ _)).add (h2.mono (le_max_right _ _))⟩
  | smul c _ h1 => obtain ⟨R, r0, h1⟩ := h1; exact ⟨R, r0, h1.smul c⟩
  | step o hR han hh _ => exact ⟨_, hR, (Cl.tau ⟨hR, han, o.sym hs o⟩ hh).an⟩

theorem Orb.T {R : ℝ} {a : ℕ → H} (o : Orb B a) (c : Cl R a) (k : ℕ) {t : ℝ} (h : |t| * R < 2 ^ k / 2) : Orb B (T k t a) := by
  induction k generalizing t a with
  | zero => rw [pow_zero] at h; exact o.step c.nn c.an h
  | succ k ih => exact ih (ih o c (half h)) (c.T k (half h)).1 (half h)

theorem T_add {R : ℝ} {a b : ℕ → H} (ca : Cl R a) (cb : Cl R b) (k : ℕ) {t : ℝ} (h : |t| * R < 2 ^ k / 2) :
    T k t (a + b) = T k t a + T k t b := by
  induction k generalizing t a b with
  | zero =>
    rw [pow_zero] at h
    have h : |t| * R < 1 := by linarith
    funext n
    simp only [T, tau, Pi.add_apply, smul_add]
    exact (ca.an.summable ca.nn h n).tsum_add (cb.an.summable cb.nn h n)
  | succ k ih =>
    have h := half h
    simp only [T]
    rw [ih ca cb h, ih (ca.T k h).1 (cb.T k h).1 h]

omit [CompleteSpace H] in
theorem T_smul (c : ℂ) (a : ℕ → H) (k : ℕ) (t : ℝ) : T k t (c • a) = c • T k t a := by
  induction k generalizing t a with
  | zero => funext n; simp only [T, tau, Pi.smul_apply, smul_comm _ c]; exact tsum_const_smul'' c
  | succ k ih => simp only [T, ih]

omit [CompleteSpace H] in
theorem T_zero (a : ℕ → H) (k : ℕ) : T k 0 a = a := by
  induction k generalizing a with
  | zero => exact tau_zero a
  | succ k ih => simp only [T, zero_div, ih]

/-- The translation by `t`: the common value of `T k t a` for large `k`. -/
def Tr (t : ℝ) (a : ℕ → H) : ℕ → H := Classical.epsilon fun b => ∀ᶠ k in atTop, T k t a = b

theorem Cl.const {R : ℝ} {a : ℕ → H} (c : Cl R a) {t : ℝ} {k : ℕ} (h : |t| * R < 2 ^ k / 2) {n : ℕ} (hn : k ≤ n) : Jet.T n t a = Jet.T k t a := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [c.T_succ n (h.trans_le ?_), ih]
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hn
    linarith

theorem Cl.ev {R : ℝ} {a : ℕ → H} (c : Cl R a) (t : ℝ) : ∀ᶠ k in atTop, Jet.T k t a = Tr t a := by
  obtain ⟨k, hk⟩ := (big R t).exists
  exact Classical.epsilon_spec (p := fun b => ∀ᶠ k in atTop, Jet.T k t a = b)
    ⟨Jet.T k t a, by filter_upwards [eventually_ge_atTop k] with n hn using c.const hk hn⟩

theorem Cl.small {R : ℝ} {a : ℕ → H} (c : Cl R a) {t : ℝ} (h : |t| * R < 1 / 2) : Tr t a = Jet.tau t a := by
  obtain ⟨k, hk⟩ := (c.ev t).exists
  rw [← hk, c.const (k := 0) (by simpa using h) (Nat.zero_le k)]; rfl

theorem Cl.Tr {R : ℝ} {a : ℕ → H} (c : Cl R a) (t : ℝ) : Cl R (Tr t a) ∧ ∀ n, ‖Tr t a n‖ = ‖a n‖ := by
  obtain ⟨k, hk, h⟩ := ((c.ev t).and (big R t)).exists
  rw [← hk]; exact c.T k h

theorem Cl.Tr_add {R : ℝ} {a : ℕ → H} (c : Cl R a) (s t : ℝ) : Jet.Tr (s + t) a = Jet.Tr s (Jet.Tr t a) := by
  obtain ⟨k, h1, h2, h3, h4⟩ := ((c.ev (s + t)).and ((c.ev t).and (((c.Tr t).1.ev s).and (big R (|s| + |t|))))).exists
  rw [← h1, ← h3, ← h2]
  exact c.T_add k (by rwa [abs_of_nonneg (by positivity)] at h4)

theorem Orb.Tr {R : ℝ} {a : ℕ → H} (o : Orb B a) (c : Cl R a) (t : ℝ) : Orb B (Tr t a) := by
  obtain ⟨k, hk, h⟩ := ((c.ev t).and (big R t)).exists
  rw [← hk]; exact o.T c k h

/-- The derivative of the translation at time zero. -/
theorem Cl.deriv {R : ℝ} {a : ℕ → H} (c : Cl R a) : HasDerivAt (fun t : ℝ => Jet.Tr t a 0) (-(I • a 1)) 0 := by
  obtain ⟨C, hC⟩ := c.an (R + 1) (lt_add_one R)
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have R0 := c.nn
  have z : Jet.Tr 0 a 0 = a 0 := by rw [c.small (by simp), tau_zero]
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ 2) ?_ (by simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
  refine Asymptotics.IsBigO.of_bound (C * (R + 1) ^ 2 * 2) ?_
  have near : ∀ᶠ t : ℝ in 𝓝 0, |t| * (R + 1) < 1 / 2 := by
    have : Tendsto (fun t : ℝ => |t| * (R + 1)) (𝓝 0) (𝓝 (|0| * (R + 1))) := (by fun_prop : Continuous fun t : ℝ => |t| * (R + 1)).tendsto 0
    exact this.eventually (gt_mem_nhds (by simp))
  filter_upwards [near] with t ht
  have x0 : 0 ≤ |t| * (R + 1) := by positivity
  have hs : |t| * R < 1 / 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)) ht
  have s := c.an.summable R0 (h := t) (by linarith) 0
  have e : Jet.Tr t a 0 - Jet.Tr 0 a 0 - (t - 0) • -(I • a 1) = ∑' m, co t (m + 2) • a (0 + (m + 2)) := by
    rw [z, c.small hs, Jet.tau, ← s.sum_add_tsum_nat_add 2]
    have : (t - 0) • -(I • a 1) = co t 1 • a (0 + 1) := by simp [co, mul_smul, smul_comm I]
    rw [this]; simp [Finset.sum_range_succ, co]; abel
  rw [e]
  have g := ((hasSum_geometric_of_lt_one x0 (by linarith)).mul_left (C * (|t| * (R + 1)) ^ 2))
  refine (tsum_of_norm_bounded g fun m => ?_).trans ?_
  · rw [norm_smul, norm_co, zero_add]
    refine (mul_le_mul_of_nonneg_left (hC (m + 2)) (by positivity)).trans (le_of_eq ?_)
    have f0 : ((m + 2)! : ℝ) ≠ 0 := by positivity
    have e (x y f : ℝ) (h : f ≠ 0) : x / f * (C * f * y) = C * (x * y) := by field_simp; ring
    rw [e _ _ _ f0, ← mul_pow, mul_assoc C, ← pow_add, add_comm 2 m]
  · have : (1 - |t| * (R + 1))⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_pow]; ring

/-- A symmetric family of analytic jets with total first entries has a unitary group. -/
theorem exists_flow (hs : ∀ a ∈ B, ∀ b ∈ B, Sym a b) (hb : ∀ a ∈ B, ∃ R, 0 ≤ R ∧ An R a)
    (hd : Dense (Submodule.span ℂ {x | ∃ a ∈ B, x = a 0} : Set H)) :
    ∃ u : ℝ → H ≃ₗᵢ[ℂ] H, (∀ s t v, u (s + t) v = u s (u t v)) ∧ (∀ v, Continuous fun t => u t v) ∧
      ∀ a ∈ B, HasDerivAt (fun t => u t (a 0)) (-(I • a 1)) 0 := by
  let S : Submodule ℂ (ℕ → H) := { carrier := {a | Orb B a}, zero_mem' := .zero, add_mem' := .add, smul_mem' := fun c _ h => .smul c h }
  let X : S →ₗ[ℂ] H := LinearMap.proj 0 ∘ₗ S.subtype
  have Xa (a : S) : X a = a.1 0 := rfl
  have dX : Dense (LinearMap.range X : Set H) := hd.mono (Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, .base ha⟩, rfl⟩))
  have cl (a : S) := a.2.cl hs hb
  let f (t : ℝ) : S →ₗ[ℂ] H :=
    { toFun := fun a => Tr t a.1 0
      map_add' := fun a b => by
        obtain ⟨R, ca⟩ := cl a
        obtain ⟨R', cb⟩ := cl b
        obtain ⟨R'', cc⟩ := cl (a + b)
        have ca := ca.mono (le_max_left R R')
        have cb := cb.mono (le_max_right R R')
        obtain ⟨k, h1, h2, h3, h4⟩ := ((ca.ev t).and ((cb.ev t).and ((cc.ev t).and (big (max R R') t)))).exists
        rw [← h1, ← h2, ← h3, ← Pi.add_apply, ← T_add ca cb k h4]; rfl
      map_smul' := fun c a => by
        obtain ⟨R, ca⟩ := cl a
        obtain ⟨R'', cc⟩ := cl (c • a)
        obtain ⟨k, h1, h2⟩ := ((ca.ev t).and (cc.ev t)).exists
        rw [← h1, ← h2, RingHom.id_apply, ← Pi.smul_apply, ← T_smul]; rfl }
  have ex (t : ℝ) := exists_extend X dX (f t) zero_le_one fun a => by
    obtain ⟨R, ca⟩ := cl a
    rw [one_mul]; exact ((ca.Tr t).2 0).le
  choose U eU nU using ex
  have le (t v) : ‖U t v‖ ≤ ‖v‖ := by simpa using (U t).le_of_opNorm_le (nU t) v
  have ext {A A' : H →L[ℂ] H} (h : ∀ a, A (X a) = A' (X a)) : A = A' :=
    DFunLike.coe_injective (DenseRange.equalizer (f := X) (by simpa [DenseRange] using dX) A.continuous A'.continuous (funext h))
  have add (s t) : U (s + t) = (U s).comp (U t) := ext fun a => by
    obtain ⟨R, ca⟩ := cl a
    have : U t (X a) = X ⟨Tr t a.1, a.2.Tr ca t⟩ := eU t a
    rw [ContinuousLinearMap.comp_apply, this, eU, eU]
    exact congrFun (ca.Tr_add s t) 0
  have one : U 0 = ContinuousLinearMap.id ℂ H := ext fun a => by
    obtain ⟨R, ca⟩ := cl a
    rw [eU]; exact congrFun ((ca.small (by simp)).trans (tau_zero _)) 0
  have inv (t v) : U (-t) (U t v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← add, neg_add_cancel, one]; rfl
  have nm (t v) : ‖U t v‖ = ‖v‖ := le_antisymm (le t v) (by simpa only [inv] using le (-t) (U t v))
  let u (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
    { toLinearEquiv := LinearEquiv.ofLinear (U t).toLinearMap (U (-t)).toLinearMap
        (LinearMap.ext fun v => by simpa using inv (-t) v) (LinearMap.ext (inv t))
      norm_map' := nm t }
  have uU (t v) : u t v = U t v := rfl
  have dv (a : S) : HasDerivAt (fun t => U t (X a)) (-(I • a.1 1)) 0 := by
    obtain ⟨R, ca⟩ := cl a
    simp only [eU]; exact ca.deriv
  have c0 (v : H) : Tendsto (fun t => U t v) (𝓝 0) (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := dX.exists_dist_lt v (by positivity : 0 < ε / 3)
    have := (dv a).continuousAt.tendsto
    simp only [one, ContinuousLinearMap.id_apply] at this
    filter_upwards [Metric.tendsto_nhds.1 this (ε / 3) (by positivity)] with t ht
    have h1 : dist (U t v) (U t (X a)) < ε / 3 := by rw [dist_eq_norm, ← map_sub, nm, ← dist_eq_norm]; exact ha
    have := dist_triangle4 (U t v) (U t (X a)) (X a) v
    rw [dist_comm (X a) v] at this
    linarith
  refine ⟨u, fun s t v => congrArg (· v) (add s t), fun v => continuous_iff_continuousAt.2 fun s => ?_, fun a ha => dv ⟨a, .base ha⟩⟩
  have h1 : Tendsto (fun t => U s (U (t - s) v)) (𝓝 s) (𝓝 (U s v)) :=
    ((U s).continuous.tendsto v).comp ((c0 v).comp (by simpa using (continuous_id.sub continuous_const).tendsto (f := fun t : ℝ => t - s) s))
  refine h1.congr fun t => ?_
  rw [← ContinuousLinearMap.comp_apply, ← add, add_sub_cancel]; rfl

end Recon.Jet
