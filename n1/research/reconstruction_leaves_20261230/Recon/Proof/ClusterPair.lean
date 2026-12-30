import Recon.Proof.KernelInsert
import LatticeDag.Split.Charges.Running

/-!
# `SmallCluster` from `ExpansionBound`

* `pow_of_points`: a bound `C |x - y|^(-a)` at the points of every shape gives the size `r^(8 - a)` with two test functions shrunk by `r`.
* `pow_front`: the fixed field may stand before the pair instead of behind it.
* `pair_small`: beside a word with value 0 the pair is one field, up to a power `δ`. That field has no part of dimension below 3, so it is at most of the order `|x - y|^(-4 + δ)`.
* `smallCluster`: with the stress tensor as the word this is the leaf.
-/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit LatticeDag.Charges LatticeDag.Decay LatticeDag.WardLabels LatticeGap.Zero

namespace Recon.Cluster

/-- The points of two disjoint compact sets, scaled by `r`, stay in one shape. -/
theorem shape_scaled {f g : Test} (s : SepA [f, g]) : ∃ κ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ r > 0,
    (∀ x ∈ tsupport (dilate r f), ‖x‖ ≤ r * M) ∧ (∀ x ∈ tsupport (dilate r g), ‖x‖ ≤ r * M) ∧
    ∀ x ∈ tsupport (dilate r f), ∀ y ∈ tsupport (dilate r g), r * d ≤ dist x y ∧ ∀ ρ, 2 * (r * M) ≤ ρ → (x, y) ∈ Shape κ ρ := by
  obtain ⟨cf, cg, dj⟩ := sepA_two.1 s
  obtain ⟨M, hM⟩ := ((cf.isCompact.union cg.isCompact).isBounded).subset_closedBall (0 : E4)
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, d ≤ dist x y := by
    obtain ⟨d, d0, h⟩ := EMetric.exists_pos_forall_lt_edist cf (isClosed_tsupport g) dj
    refine ⟨d, d0, fun x hx y hy => ?_⟩
    have := h x hx y hy
    rw [edist_nndist, ENNReal.coe_lt_coe] at this
    exact_mod_cast this.le
  have M1 : 0 < max M 1 := by positivity
  refine ⟨max M 1 / d, d, max M 1, d0, M1, fun r r0 => ?_⟩
  have mm : r * M ≤ r * max M 1 := by gcongr; exact le_max_left _ _
  have nf : ∀ x ∈ tsupport (dilate r f), ‖x‖ ≤ r * max M 1 := fun x hx => by
    have := mem_closedBall_zero_iff.1 (hM (.inl (dilate_support r0 f hx)))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0] at this
    exact this.trans mm
  have ng : ∀ x ∈ tsupport (dilate r g), ‖x‖ ≤ r * max M 1 := fun x hx => by
    have := mem_closedBall_zero_iff.1 (hM (.inr (dilate_support r0 g hx)))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_le_iff₀ r0] at this
    exact this.trans mm
  refine ⟨nf, ng, fun x hx y hy => ?_⟩
  have dd := hd _ (dilate_support r0 f hx) _ (dilate_support r0 g hy)
  rw [dist_smul₀, norm_inv, Real.norm_of_nonneg r0.le, le_inv_mul_iff₀ r0] at dd
  have k : r * max M 1 ≤ max M 1 / d * dist x y := by
    calc r * max M 1 = max M 1 / d * (r * d) := by field_simp; ring
      _ ≤ _ := by gcongr
  refine ⟨dd, fun ρ hρ => ⟨fun e => ?_, ?_, (nf x hx).trans k, (ng y hy).trans k⟩⟩
  · change x = y at e
    subst e; rw [dist_self] at dd; nlinarith [mul_pos r0 d0]
  · exact (dist_le_norm_add_norm x y).trans (by linarith [nf x hx, ng y hy])

theorem norm_dilate {r : ℝ} (r0 : 0 < r) (f : Test) : ∫ x, ‖dilate r f x‖ = r ^ 4 * ∫ x, ‖f x‖ := by
  simp only [dilate_apply r0.ne']
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x : E4 => ‖f x‖) r0.le]
  simp [E4]

/-- **From points to test functions.** A bound at the points of every shape gives the size of the word with two shrinking test functions. -/
theorem pow_of_points {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ} (cl : Clauses T K) (rep : Rep K ω) {l : Word T.L} (sl : SepA (tests l))
    (hl : ∀ f ∈ tests l, (0 : E4) ∉ tsupport f) (u u' : T.L) {a : ℝ} (a0 : 0 ≤ a)
    (h : ∀ κ : ℝ, ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x y, (x, y) ∈ Shape κ ρ → ∀ f g : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ∀ s > 0, ∀ᶠ j in atTop,
      ‖ω ((u, f j) :: (u', g j) :: l)‖ ≤ C * dist x y ^ (-a) + s) {f g : Test} (s : SepA [f, g]) :
    Pow (8 - a) fun r => ω ((u, dilate r f) :: (u', dilate r g) :: l) := by
  obtain ⟨G, -, -, G3, G4⟩ := Regular.point_insert T K ω cl rep 2 l sl
  obtain ⟨κ, d, M, d0, M0, sh⟩ := shape_scaled s
  obtain ⟨C, ρ, ρ0, hC⟩ := h κ
  obtain ⟨t, t0, ht⟩ := Regular.ball_free (tests l) hl
  obtain ⟨cf, cg, dj⟩ := sepA_two.1 s
  refine ⟨|C| * d ^ (-a) * ((∫ x, ‖f x‖) * ∫ x, ‖g x‖), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ρ t / (2 * M) by positivity)] with r hr
  have r0 : 0 < r := hr.1
  obtain ⟨nf, ng, sh⟩ := sh r r0
  have small : 2 * (r * M) < min ρ t := by have := (lt_div_iff₀ (by positivity)).1 hr.2; linarith
  have away {x : E4} (hx : ‖x‖ ≤ r * M) : ∀ k ∈ tests l, x ∉ tsupport k := fun k hk =>
    ht k hk x (by have := small.trans_le (min_le_right _ _); nlinarith [mul_pos r0 M0])
  have two (f' g' : Test) : List.ofFn (fun i : Fin 2 => (![u, u'] i, ![f', g'] i)) ++ l = (u, f') :: (u', g') :: l := by simp [List.ofFn_succ]
  have sd : SepA (tests ((u, dilate r f) :: (u', dilate r g) :: l)) := by
    change SepA (dilate r f :: dilate r g :: tests l)
    rw [WardLabels.sepA_cons, WardLabels.sepA_cons]
    refine ⟨dilate_compact r0 cf, fun k hk => ?_, dilate_compact r0 cg, fun k hk => Set.disjoint_left.2 fun x hx => away (ng x hx) k hk, sl⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact dilate_disjoint r0 dj
    · exact Set.disjoint_left.2 fun x hx => away (nf x hx) k hk
  have val := G3 ![u, u'] ![dilate r f, dilate r g] (by rw [two]; exact sd)
  rw [two] at val
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at val
  -- the bound at the points
  have pt (x : Fin 2 → E4) (hx : x 0 ∈ tsupport (dilate r f)) (hy : x 1 ∈ tsupport (dilate r g)) :
      ‖G x ![u, u']‖ ≤ |C| * (r * d) ^ (-a) := by
    obtain ⟨dd, sp⟩ := sh _ hx _ hy
    have sp := sp ρ (small.le.trans (min_le_left _ _))
    have ne : x 0 ≠ x 1 := sp.1
    have hw : x ∈ Regular.Away l 2 := by
      refine ⟨fun i j e => ?_, fun i => ?_⟩
      · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e ne | exact absurd e.symm ne
      · fin_cases i
        · exact away (nf _ hx)
        · exact away (ng _ hy)
    obtain ⟨e, he⟩ := exists_shrinks (x 0)
    obtain ⟨e', he'⟩ := exists_shrinks (x 1)
    have lim := G4 x hw ![u, u'] ![e, e'] fun i => by fin_cases i <;> assumption
    have two' (j : ℕ) : List.ofFn (fun i : Fin 2 => (![u, u'] i, (![e, e'] : Fin 2 → ℕ → Test) i j)) ++ l = (u, e j) :: (u', e' j) :: l := by
      simp [List.ofFn_succ]
    simp only [two'] at lim
    have b1 : ‖G x ![u, u']‖ ≤ C * dist (x 0) (x 1) ^ (-a) :=
      le_of_forall_pos_le_add fun s s0 => le_of_tendsto lim.norm (hC _ _ sp e e' he he' s s0)
    refine b1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg dist_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos r0 d0) dd (by linarith)) (abs_nonneg _)
  have int : Integrable fun x : Fin 2 → E4 => |C| * (r * d) ^ (-a) * (‖dilate r f (x 0)‖ * ‖dilate r g (x 1)‖) := by
    refine Integrable.const_mul ?_ _
    simpa only [norm_mul] using (two_int (dilate r f) (dilate r g)).norm
  rw [val]
  refine (norm_integral_le_of_norm_le int (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul]
    by_cases z : dilate r f (x 0) = 0
    · simp [z]
    by_cases z' : dilate r g (x 1) = 0
    · simp [z']
    exact mul_le_mul_of_nonneg_right (pt x (subset_tsupport _ z) (subset_tsupport _ z')) (by positivity)
  · rw [integral_const_mul, two_prod_real (fun x => ‖dilate r f x‖) fun x => ‖dilate r g x‖, norm_dilate r0, norm_dilate r0,
      Real.mul_rpow r0.le d0.le, show (8 : ℝ) - a = (8 : ℕ) + -a by push_cast; ring, Real.rpow_add r0, Real.rpow_natCast]
    ring

variable {T : Theory}

/-- A label is the sum of an even and an odd one of the same dimension. -/
theorem halves (R : LabelRotations T) {n : ℕ} {V : T.L} (h : V ∈ T.dim n) :
    ∃ a ∈ T.dim n, ∃ b ∈ T.dim n, V = a + b ∧ T.par a = a ∧ T.par b = -b := by
  have p : T.par V ∈ T.dim n := R.rot_dim _ n V h
  have pp : T.par (T.par V) = V := by
    rw [Theory.par, ← Module.End.mul_apply, ← map_mul, show ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 by ext <;> simp]; simp
  refine ⟨(1 / 2 : ℂ) • (V + T.par V), Submodule.smul_mem _ _ (add_mem h p), (1 / 2 : ℂ) • (V - T.par V), Submodule.smul_mem _ _ (sub_mem h p), ?_, ?_, ?_⟩
  · module
  · rw [map_smul, map_add, pp, add_comm]
  · rw [map_smul, map_sub, pp]; module

/-- Neighbours with a parity can be exchanged up to a sign. -/
theorem exchange {ω : Word T.L → ℂ} (L : Local T ω) {V W : T.L} (hV : T.par V = V ∨ T.par V = -V) (hW : T.par W = W ∨ T.par W = -W) :
    ∃ σ : ℂ, ∀ (l₁ l₂ : Word T.L) (f g : Test), SepA (tests (l₁ ++ (V, f) :: (W, g) :: l₂)) →
      ω (l₁ ++ (V, f) :: (W, g) :: l₂) = σ * ω (l₁ ++ (W, g) :: (V, f) :: l₂) := by
  rcases hV with e | e
  · exact ⟨1, fun l₁ l₂ f g s => by rw [one_mul]; exact L.rules.even l₁ l₂ V W f g s e⟩
  rcases hW with e' | e'
  · refine ⟨1, fun l₁ l₂ f g s => ?_⟩
    rw [one_mul]
    refine (L.rules.even l₁ l₂ W V g f (sepA_perm ?_ s) e').symm
    exact ((List.Perm.swap _ _ _).append_left l₁).map _
  · exact ⟨-1, fun l₁ l₂ f g s => by rw [neg_one_mul]; exact L.rules.odd l₁ l₂ V W f g s e e'⟩

/-- **The order of the fields.** If the size is known with `W` behind the pair, it is known with `W` in front. No parity is assumed. -/
theorem pow_front (R : LabelRotations T) {ω : Word T.L → ℂ} (L : Local T ω) {n m k : ℕ} {c : ℝ} {h f g : Test}
    (sep : ∃ r₀ > (0 : ℝ), ∀ r > 0, r < r₀ → SepA [h, dilate r f, dilate r g])
    (H : ∀ W ∈ T.dim k, ∀ u ∈ T.dim n, ∀ u' ∈ T.dim m, Pow c fun r => ω [(u, dilate r f), (u', dilate r g), (W, h)]) :
    ∀ W ∈ T.dim k, ∀ u ∈ T.dim n, ∀ u' ∈ T.dim m, Pow c fun r => ω [(W, h), (u, dilate r f), (u', dilate r g)] := by
  obtain ⟨r₀, r1, sep⟩ := sep
  have cong {E F : ℝ → ℂ} (h : Pow c E) (e : ∀ r > 0, r < r₀ → F r = E r) : Pow c F := by
    obtain ⟨C, h⟩ := h
    refine ⟨C, ?_⟩
    filter_upwards [h, Ioo_mem_nhdsGT r1] with r h hr
    rwa [e r hr.1 hr.2]
  have hom {W u u' : T.L} (hW : W ∈ T.dim k) (hu : u ∈ T.dim n) (hu' : u' ∈ T.dim m) (pW : T.par W = W ∨ T.par W = -W)
      (pu : T.par u = u ∨ T.par u = -u) (pu' : T.par u' = u' ∨ T.par u' = -u') : Pow c fun r => ω [(W, h), (u, dilate r f), (u', dilate r g)] := by
    obtain ⟨σ, h1⟩ := exchange L pW pu
    obtain ⟨σ', h2⟩ := exchange L pW pu'
    refine cong ((H W hW u hu u' hu').mul (σ * σ')) fun r hr hr' => ?_
    have s := sep r hr hr'
    have a := h1 [] [(u', dilate r g)] h (dilate r f) s
    have b := h2 [(u, dilate r f)] [] h (dilate r g) (sepA_perm (List.Perm.swap _ _ _) s)
    simp only [List.nil_append, List.singleton_append] at a b
    rw [a, b, mul_assoc]
  intro W hW u hu u' hu'
  obtain ⟨W₁, hW₁, W₂, hW₂, rfl, p₁, p₂⟩ := halves R hW
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl, q₁, q₂⟩ := halves R hu
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl, s₁, s₂⟩ := halves R hu'
  have e3 {W u : T.L} (h1 : Pow c fun r => ω [(W, h), (u, dilate r f), (v₁, dilate r g)]) (h2 : Pow c fun r => ω [(W, h), (u, dilate r f), (v₂, dilate r g)]) :
      Pow c fun r => ω [(W, h), (u, dilate r f), (v₁ + v₂, dilate r g)] :=
    cong (h1.add h2) fun r hr hr' => by simpa using L.rules.label [(W, h), (u, dilate r f)] [] v₁ v₂ 1 (dilate r g) (sep r hr hr')
  have e2 {W v : T.L} (h1 : Pow c fun r => ω [(W, h), (u₁, dilate r f), (v, dilate r g)]) (h2 : Pow c fun r => ω [(W, h), (u₂, dilate r f), (v, dilate r g)]) :
      Pow c fun r => ω [(W, h), (u₁ + u₂, dilate r f), (v, dilate r g)] :=
    cong (h1.add h2) fun r hr hr' => by simpa using L.rules.label [(W, h)] [(v, dilate r g)] u₁ u₂ 1 (dilate r f) (sep r hr hr')
  have e1 {u v : T.L} (h1 : Pow c fun r => ω [(W₁, h), (u, dilate r f), (v, dilate r g)]) (h2 : Pow c fun r => ω [(W₂, h), (u, dilate r f), (v, dilate r g)]) :
      Pow c fun r => ω [(W₁ + W₂, h), (u, dilate r f), (v, dilate r g)] :=
    cong (h1.add h2) fun r hr hr' => by simpa using L.rules.label [] [(u, dilate r f), (v, dilate r g)] W₁ W₂ 1 h (sep r hr hr')
  exact e1 (e2 (e3 (hom hW₁ hu₁ hv₁ (.inl p₁) (.inl q₁) (.inl s₁)) (hom hW₁ hu₁ hv₂ (.inl p₁) (.inl q₁) (.inr s₂)))
      (e3 (hom hW₁ hu₂ hv₁ (.inl p₁) (.inr q₂) (.inl s₁)) (hom hW₁ hu₂ hv₂ (.inl p₁) (.inr q₂) (.inr s₂))))
    (e2 (e3 (hom hW₂ hu₁ hv₁ (.inr p₂) (.inl q₁) (.inl s₁)) (hom hW₂ hu₁ hv₂ (.inr p₂) (.inl q₁) (.inr s₂)))
      (e3 (hom hW₂ hu₂ hv₁ (.inr p₂) (.inr q₂) (.inl s₁)) (hom hW₂ hu₂ hv₂ (.inr p₂) (.inr q₂) (.inr s₂))))

/-- Beside a word with value zero, two fields of dimension three at the distance `r` have the size `r^(4 + δ)`, since no field has a dimension below three. -/
theorem pair_small {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ} (cl : Clauses T K) (rep : Rep K ω) (five : T.dim 5 = ⊥) (S : SharpRemainder T ω 6 6 12) :
    ∃ c > (0 : ℝ), ∀ l : Word T.L, SepA (tests l) → (∀ f ∈ tests l, (0 : E4) ∉ tsupport f) → ω l = 0 → ∀ u ∈ T.dim 6, ∀ u' ∈ T.dim 6,
      ∀ f g : Test, SepA [f, g] → Pow (2 + c) fun r => ω ((u, dilate r f) :: (u', dilate r g) :: l) := by
  obtain ⟨δ, _, δ0, S⟩ := S
  refine ⟨2 + min δ 1, by positivity, fun l sl hl z u hu u' hu' f g s => ?_⟩
  have e : 2 + (2 + min δ 1) = 8 - (4 - min δ 1) := by ring
  rw [e]
  refine pow_of_points cl rep sl hl u u' (by linarith [min_le_right δ 1]) (fun κ => ?_) s
  obtain ⟨r, D, r0, r1, S⟩ := S κ
  obtain ⟨-, -, size, rem, -⟩ := S u hu u' hu'
  obtain ⟨a, -, ha⟩ := Regular.one_of_insert Regular.point_insert cl rep l sl
  obtain ⟨C, hC⟩ := size 5 (a 0) fun U hU => by rw [five, Submodule.mem_bot] at hU; rw [hU, map_zero]
  obtain ⟨C', ρ, ρ0, hC'⟩ := rem l sl hl
  have self : Turned T 1 1 l l := List.forall₂_same.2 fun p _ => ⟨by change _ = T.rot 1 _; simp, fun x x' e => by
    rw [euc_inj (x := x') (y := x) (by simpa using e)]⟩
  refine ⟨|C| + |C'|, min ρ r, lt_min ρ0 r0, fun x y hp f g hf hg s s0 => ?_⟩
  obtain ⟨e, he⟩ := exists_shrinks (0 : E4)
  have d0 : 0 < dist x y := dist_pos.2 hp.1
  have d1 : dist x y ≤ 1 := hp.2.1.trans ((min_le_right _ _).trans r1)
  have h1 := hC' 1 1 (one_mem (unitary M2)) (one_mem (unitary M2)) l self x y ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp.2.2⟩ f g e hf hg he
    (s / 2) (by positivity)
  have h2 := hC x y ⟨hp.1, hp.2.1.trans (min_le_right _ _), hp.2.2⟩
  have w {C ε : ℝ} (k : -(4 - min δ 1) ≤ ε) : C * dist x y ^ ε ≤ |C| * dist x y ^ (-(4 - min δ 1)) :=
    mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_ge d0 d1 k) (Real.rpow_nonneg d0.le _) (abs_nonneg _)
  have w1 := h2.trans (w (by push_cast; linarith [min_le_left δ 1]))
  have w2 := w (C := C') (ε := δ) (by linarith [min_le_right δ 1])
  have h3 := (ha 0 hl (D x y u u') e he).norm.eventually (gt_mem_nhds (show ‖a 0 (D x y u u')‖ < |C| * dist x y ^ (-(4 - min δ 1)) + s / 2 by linarith))
  filter_upwards [h1, h3] with j h1 h3
  rw [z, mul_zero, sub_zero] at h1
  calc _ = ‖(ω ((u, f j) :: (u', g j) :: l) - ω ((D x y u u', e j) :: l)) + ω ((D x y u u', e j) :: l)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- **`SmallCluster` from `ExpansionBound`.** Two fields of dimension three, so `n = m = 6`, and one field of dimension at most six behind them, so `o = 12`. -/
theorem smallCluster {P : Programme} {E : Euclid P} (lf : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E)
    (core : ExpansionBound P) : SmallCluster P := by
  intro s onto e0 q e ω hq he hω
  have B := built lf c chosen s
  have cl := clauses (lf.points s) (lf.trans s) (lf.rot s) (lf.der s) B
  have R := rep_of_limit words s B hq he hω
  have L := local_of_limit lf c chosen words s hq he hω
  obtain ⟨c, c0, hc⟩ := pair_small cl R (dim_five B) (core s onto e0 q e ω hq he hω 6 6 12 (by decide) (by decide))
  refine ⟨c, c0, fun μ ν u hu u' hu' h f g ch h0 sfg => ?_⟩
  obtain ⟨k, hk⟩ := B.spaces.dim_top ((P.limit s).T.Θ μ ν)
  have one (W : (P.limit s).T.L) : SepA (tests [(W, h)]) := by simpa [tests, SepA] using ch
  have away (W : (P.limit s).T.L) : ∀ f ∈ tests [(W, h)], (0 : E4) ∉ tsupport f := by simpa [tests] using h0
  obtain ⟨cf, cg, dj⟩ := sepA_two.1 sfg
  obtain ⟨κ, d, M, d0, M0, sh⟩ := shape_scaled sfg
  obtain ⟨t, t0, ht⟩ := Regular.ball_free [h] (by simpa using h0)
  have sep : ∃ r₀ > (0 : ℝ), ∀ r > 0, r < r₀ → SepA [h, dilate r f, dilate r g] := by
    refine ⟨t / M, by positivity, fun r r0 hr => ?_⟩
    obtain ⟨nf, ng, -⟩ := sh r r0
    have sm : r * M < t := (lt_div_iff₀ M0).1 hr
    rw [WardLabels.sepA_cons]
    refine ⟨ch, fun k hk => Set.disjoint_right.2 fun x hx => ?_, sepA_two.2 ⟨dilate_compact r0 cf, dilate_compact r0 cg, dilate_disjoint r0 dj⟩⟩
    have nx : ‖x‖ ≤ r * M := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact nf x hx
      · exact ng x hx
    exact ht h (by simp) x (nx.trans_lt sm)
  exact pow_front B.rotations L sep (fun W _ u hu u' hu' => hc _ (one W) (away W) (L.single W h ch) u hu u' hu' f g sfg) _ hk u hu u' hu'

end Recon.Cluster

#print axioms Recon.Cluster.smallCluster
