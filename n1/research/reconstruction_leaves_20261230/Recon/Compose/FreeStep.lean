import Recon.Stmt.FreeStep

/-!
# `ScalarStep M` from finite facts about `M`

[OA Chiral ring relation, section 5], without the charge.
-/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Matrix GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit Function

namespace Recon.Free

variable {M : Free} {T : GoT.Theory}

/-! ## Small lemmas -/

section small
variable {F : Frame M T} {N : ℕ} {σ : ℕ → ℕ}

theorem tw_left {l r : ℤ} {V : T.L} (h : TW T l r V) : Sl2.Wt (left T) l V := fun w => by simpa [Sl2.dg_one] using h w 1

theorem tw_db (lr : LabelRules T) {l r : ℤ} {V : T.L} (h : TW T l r V) : TW T l (r - 1) (T.δb 0 V) := fun w z => by
  rw [lr.rot_δb, h, inv_dg, _root_.zpow_sub_one]
  simp only [Fin.sum_univ_two, map_smul, smul_smul]
  simp; ring_nf

/-- Rotations of variations by a left rotation and the right torus. -/
theorem var_rot (lr : LabelRules T) (ro : LabelRotations T) {n : ℕ} (A : SL) (z : ℂˣ) {V : T.L} (h : V ∈ Var T n) : T.rot (A, Sl2.dg z) V ∈ Var T n
    := by
  obtain ⟨W, hW, rfl⟩ := h
  refine ⟨((z⁻¹ : ℂˣ) : ℂ) • T.rot (A, Sl2.dg z) W, Submodule.smul_mem _ _ (ro.rot_dim _ _ _ hW), ?_⟩
  rw [lr.rot_δb, inv_dg]; simp [Fin.sum_univ_two]

theorem tw_zero (h : F.Free3) {l r : ℤ} (c : ∀ v, MW M N l r v → v = 0) {V : T.L} (hV : V ∈ T.dim N) (w : TW T l r V) : V = 0 := by
  obtain ⟨e, he⟩ := h.same N
  have := c (e ⟨V, hV⟩) fun a b => by
    rw [← he _ ⟨V, hV⟩ ((((a ^ l : ℂˣ) : ℂ) * ((b ^ r : ℂˣ) : ℂ)) • ⟨V, hV⟩) (w a b).symm, map_smul]
  exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff e).1 this)

theorem mw_lim (h : F.Free3) (hσ : Tendsto σ atTop atTop) {l r : ℤ} {u : ℕ → T.L} {v : M.X N} (lu : F.To N σ u v) (w : ∀ i, TW T l r (u i)) : MW M N
    l r v :=
  fun a b => (h.rot _ _ _ _ _ hσ lu).unique ((lu.smul _).congr fun i => (w i a b).symm)

theorem im_lim (h : F.Free3) (hσ : Tendsto σ atTop atTop) (x : M.X N) : M.δb N 0 x ∈ Lim F (N + 1) σ (Var T N) :=
  ⟨_, fun _ => Submodule.smul_mem _ _ ⟨_, Subtype.coe_prop _, rfl⟩, h.δb 0 N σ _ x hσ (F.lift N σ x)⟩

theorem to_inc {u : ℕ → T.L} {v : M.X N} (sp : LabelSpaces T) (l : F.To N σ u v) : F.To (N + 1) σ u (M.inc N v) := by
  obtain ⟨a, ha, la⟩ := l
  refine ⟨fun i => ⟨a i, sp.dim_mono (Nat.le_succ N) (Subtype.coe_prop _)⟩, ha, ?_⟩
  simp only [F.step N _ (a _) ⟨a _, sp.dim_mono (Nat.le_succ N) (Subtype.coe_prop _)⟩ rfl]
  exact ((M.inc N).continuous_of_finiteDimensional.tendsto v).comp la

theorem lim_lift (sp : LabelSpaces T) {B : Submodule ℂ T.L} {v : M.X 6} (h : v ∈ Lim F 6 σ B) : lift6 M v ∈ Lim F 12 σ B := by
  obtain ⟨b, hb, l⟩ := h
  exact ⟨b, hb, to_inc sp (to_inc sp (to_inc sp (to_inc sp (to_inc sp (to_inc sp l)))))⟩

theorem lim_comp {B : Submodule ℂ T.L} {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) {v : M.X N} (h : v ∈ Lim F N σ B) : v ∈ Lim F N (σ ∘ τ) B := by
  obtain ⟨b, hb, l⟩ := h; exact ⟨b ∘ τ, fun _ => hb _, l.comp hτ⟩

theorem lim_mono {B B' : Submodule ℂ T.L} (hB : B ≤ B') : Lim F N σ B ≤ Lim F N σ B' := fun _ ⟨b, hb, l⟩ => ⟨b, fun i => hB (hb i), l⟩

/-- Two independent fields have, along a subsequence, two independent limits. -/
theorem lim_pair (σ : ℕ → ℕ) {a b : T.L} (ha : a ∈ T.dim N) (hb : b ∈ T.dim N) (li : ∀ x y : ℂ, x • a + y • b = 0 → x = 0 ∧ y = 0) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ v ∈ Lim F N (σ ∘ τ) (Submodule.span ℂ {a, b}), ∃ w ∈ Lim F N (σ ∘ τ) (Submodule.span ℂ {a, b}),
      ∀ x y : ℂ, x • v + y • w = 0 → x = 0 ∧ y = 0 := by
  have a0 : a ≠ 0 := fun h => one_ne_zero (li 1 0 (by simp [h])).1
  obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal σ ha a0
  have nb : b ∉ Submodule.span ℂ {a} := fun h => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact neg_ne_zero.2 one_ne_zero (li c (-1) (by rw [hc]; simp)).2
  obtain ⟨ρ, s, d, w, hρ, w1, hd, lw, o⟩ := F.extremal (σ ∘ τ) hb _ nb
  have l' := l.comp hρ.tendsto_atTop
  have vw : ⟪v, w⟫_ℂ = 0 := o _ v (fun i => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)) l'
  have w0 : w ≠ 0 := fun h => by simp [h] at w1
  refine ⟨τ ∘ ρ, hτ.comp hρ, v, ⟨_, fun i => Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), l'⟩, w, ⟨_, fun i => add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.span_mono (by simp) (hd i)), lw⟩, fun x y e => ?_⟩
  have e1 := congrArg (fun u => ⟪v, u⟫_ℂ) e
  have e2 := congrArg (fun u => ⟪u, w⟫_ℂ) e
  simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, vw, mul_zero, add_zero, zero_add, inner_zero_right,
      inner_zero_left] at e1 e2
  exact ⟨(mul_eq_zero.1 e1).resolve_right (inner_self_ne_zero.2 v0), by simpa using (mul_eq_zero.1 e2).resolve_right (inner_self_ne_zero.2 w0)⟩

/-- The bound (8) of the note for a field whose variation has the top dimension; copied from `exact_of_weight`. -/
theorem ratio (z : F.Sizes) {a : ℕ} {S : T.L} (Sd : S ∈ T.dim a) (top : T.δb 0 S ∉ T.dim a) :
    ∃ C : ℝ, ∀ i (S' : T.dim a) (E' : T.dim (a + 1)), (S' : T.L) = S → (E' : T.L) = T.δb 0 S →
      ‖F.J a i S'‖ ≤ C * F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) * ‖F.J (a + 1) i E'‖ := by
  obtain ⟨C₁, h₁⟩ := z.up a ⟨S, Sd⟩
  obtain ⟨ℓ, l1, l0⟩ : ∃ ℓ : T.L →ₗ[ℂ] ℂ, ℓ (T.δb 0 S) = 1 ∧ ∀ V ∈ T.dim a, ℓ V = 0 := by
    have q0 : (T.dim a).mkQ (T.δb 0 S) ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using top
    obtain ⟨g, hg⟩ : ∃ g : (T.L ⧸ T.dim a) →ₗ[ℂ] ℂ, g ((T.dim a).mkQ (T.δb 0 S)) ≠ 0 := by
      by_contra hh; push_neg at hh; exact q0 (Sl2.dual_zero hh)
    refine ⟨(g ((T.dim a).mkQ (T.δb 0 S)))⁻¹ • g ∘ₗ (T.dim a).mkQ, inv_mul_cancel₀ hg, fun V hV => ?_⟩
    have : (T.dim a).mkQ V = 0 := (Submodule.Quotient.mk_eq_zero _).2 hV
    rw [LinearMap.smul_apply, LinearMap.comp_apply, this, map_zero, smul_zero]
  obtain ⟨C₂, h₂⟩ := z.down a ℓ l0
  refine ⟨|C₁| * |C₂|, fun i S' E' e1 e2 => ?_⟩
  have r0 : 0 < F.r i := lt_of_lt_of_le one_pos (z.r_pos i)
  set p : ℝ := (a : ℝ) / 2 - 4 + 2 / 100
  set q : ℝ := 4 - ((a : ℝ) + 1) / 2 + 2 / 100
  have A : ‖F.J a i S'‖ ≤ |C₁| * F.r i ^ p := by
    rw [show S' = ⟨S, Sd⟩ from Subtype.ext e1]
    exact (h₁ i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have B : 1 ≤ |C₂| * F.r i ^ q * ‖F.J (a + 1) i E'‖ := by
    have := h₂ i (F.J (a + 1) i E')
    rw [LinearEquiv.symm_apply_apply, e2, l1, norm_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _))
  have pq : F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) = F.r i ^ p * F.r i ^ q := by
    rw [← Real.rpow_add r0]; congr 1; simp only [p, q]; ring
  calc ‖F.J a i S'‖ ≤ |C₁| * F.r i ^ p * 1 := by rw [mul_one]; exact A
    _ ≤ |C₁| * F.r i ^ p * (|C₂| * F.r i ^ q * ‖F.J (a + 1) i E'‖) := by gcongr
    _ = _ := by rw [pq]; ring

end small

/-! ## The square is a limit of variations -/

/-- [Steps 1, 2 of the note.] `S²` is a limit of variations along a sequence of levels. -/
theorem square_lim (vw : VarWt) (lw : Lowest) (wl : WeightLim) (f : FreeFacts M) {t : Table M} (s : ScalarFacts M t)
    (sp : LabelSpaces T) (ro : LabelRotations T) (ld : LabelCharges T) (lr : LabelRules T) (F : Frame M T) (h : F.Free3) (z : F.Sizes) (sh : F.Shell)
    {C : T.L} (Cd : C ∈ T.dim 8) (Cs : T.LeftScalar 4 C) (Cn : T.δb 0 C ≠ 0) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ t.S2 ∈ Lim F 12 σ (Var T 11) := by
  have sq (W : T.L) : T.δb 0 (T.δb 0 W) = 0 := by
    have : (2 : ℂ) • T.δb 0 (T.δb 0 W) = 0 := by rw [two_smul, lr.anti]
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  -- there is no field of a large weight, and no closed one of a left weight that has no primitive
  have cnt {N : ℕ} {l r : ℤ} (hN : (N : ℤ) < |l| + |r| + 4) {V : T.L} (hV : V ∈ T.dim N) (w : TW T l r V) : V = 0 :=
    tw_zero h (fun v hv => s.count N l r v hv hN) hV w
  have cl {n : ℕ} {l r : ℤ} (l0 : l ≠ 0) (hN : (n : ℤ) < |l| + |r + 1| + 4) {V : T.L} (hV : V ∈ T.dim (n + 1)) (c : T.δb 0 V = 0) (w : TW T l r V) :
      V = 0 := by
    obtain ⟨Y, hY, wY, rfl⟩ := vw T sp ro lr n l r V (exact_of_weight F h z sh f sp ro ld lr Cd Cs Cn hV c l0 (tw_left w)) w
    rw [cnt hN hY wY, map_zero]
  -- two closed fields of dimension five
  obtain ⟨Y₁, Y₂, d₁, d₂, w₁, w₂, li⟩ : ∃ Y₁ Y₂ : T.L, Y₁ ∈ T.dim 9 ∧ Y₂ ∈ T.dim 9 ∧ TW T (-2) 3 Y₁ ∧ TW T (-2) 3 Y₂ ∧
      ∀ x y : ℂ, x • Y₁ + y • Y₂ = 0 → x = 0 ∧ y = 0 := by
    obtain ⟨a, b, li, wa, wb⟩ := s.pair
    obtain ⟨e, he⟩ := h.same 9
    have tr (a : M.X 9) (w : MW M 9 (-2) 3 a) : TW T (-2) 3 (e.symm a : T.dim 9) := fun x y => by
      have := he (Sl2.dg x, Sl2.dg y) (e.symm a) ⟨_, ro.rot_dim _ 9 _ (Subtype.coe_prop _)⟩ rfl
      rw [e.apply_symm_apply, w x y] at this
      have := congrArg e.symm this
      rw [e.symm_apply_apply, map_smul] at this
      exact congrArg Subtype.val this
    refine ⟨_, _, Subtype.coe_prop (e.symm a), Subtype.coe_prop (e.symm b), tr a wa, tr b wb, fun x y hxy => li x y ?_⟩
    have : x • e.symm a + y • e.symm b = 0 := Subtype.ext hxy
    rwa [← map_smul, ← map_smul, ← map_add, LinearEquiv.map_eq_zero_iff] at this
  have comb (x y : ℂ) : TW T (-2) 3 (x • Y₁ + y • Y₂) := fun a b => by
    rw [map_add, map_smul, map_smul, w₁, w₂]; module
  have li' (x y : ℂ) (e : x • T.δb 0 Y₁ + y • T.δb 0 Y₂ = 0) : x = 0 ∧ y = 0 :=
    li x y (cl (n := 8) (by norm_num) (by norm_num) (add_mem (Submodule.smul_mem _ _ d₁) (Submodule.smul_mem _ _ d₂)) (by simpa using e) (comb x y))
  obtain ⟨τ, hτ, v, hv, w, hw, lvw⟩ := lim_pair (F := F) id (ld.δ_dim 0 9 _ d₁).2 (ld.δ_dim 0 9 _ d₂).2 li'
  have tτ : Tendsto (id ∘ τ) atTop atTop := hτ.tendsto_atTop
  have inspan {V : T.L} (hV : V ∈ Submodule.span ℂ {T.δb 0 Y₁, T.δb 0 Y₂}) : ∃ Y ∈ T.dim 9, TW T (-2) 3 Y ∧ V = T.δb 0 Y := by
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hV
    exact ⟨_, add_mem (Submodule.smul_mem _ x d₁) (Submodule.smul_mem _ y d₂), comb x y, by simp⟩
  have spanc {V : T.L} (hV : V ∈ Submodule.span ℂ {T.δb 0 Y₁, T.δb 0 Y₂}) : T.δb 0 V = 0 := by obtain ⟨Y, -, -, rfl⟩ := inspan hV; exact sq Y
  have form {v : M.X 10} (hv : v ∈ Lim F 10 (id ∘ τ) (Submodule.span ℂ {T.δb 0 Y₁, T.δb 0 Y₂})) : ∃ x y z : ℂ, v = x • t.U + y • t.G + z • t.P := by
    obtain ⟨b, hb, l⟩ := hv
    refine s.ten v (Frame.closed_lim h tτ l fun i => spanc (hb i)) (mw_lim h tτ l fun i => ?_) fun x =>
      (h.rot _ _ _ _ _ tτ l).unique (l.congr fun i => ?_)
    · obtain ⟨Y, -, wY, e⟩ := inspan (hb i)
      rw [e]; simpa using tw_db lr wY
    · obtain ⟨Y, hY, wY, e⟩ := inspan (hb i)
      have := left_δb lr (Sl2.lo x) Y
      rw [left_apply, left_apply, lw T sp ro 9 (-2) 3 Y hY wY (fun l' hl W hW w => cnt (by
        rw [abs_of_neg (by omega : l' < 0)]; norm_num; omega) hW w)] at this
      rw [e, ← this]
  -- one of the limits has a component `U`
  obtain ⟨v, hv, x, y, z', ev, x0⟩ : ∃ v ∈ Lim F 10 (id ∘ τ) (Submodule.span ℂ {T.δb 0 Y₁, T.δb 0 Y₂}), ∃ x y z : ℂ, v = x • t.U + y • t.G + z • t.P
      ∧ x ≠ 0 := by
    refine by_contra fun hn => ?_
    push_neg at hn
    obtain ⟨x, y, z₁, e⟩ := form hv
    obtain ⟨x', y', z', e'⟩ := form hw
    rw [hn v hv _ _ _ e, zero_smul, zero_add] at e
    rw [hn w hw _ _ _ e', zero_smul, zero_add] at e'
    have dt : y * z' - y' * z₁ ≠ 0 := fun d => by
      have a := lvw z' (-z₁) (by
        rw [e, e']; have : z' * y = z₁ * y' := by linear_combination d
        have : (z' * y - z₁ * y') • t.G = 0 := by rw [this, sub_self, zero_smul]
        rw [← this]; module)
      have b := lvw (-y') y (by
        rw [e, e', a.1, neg_eq_zero.1 a.2]; module)
      exact one_ne_zero (lvw 1 0 (by rw [e, b.2, neg_eq_zero.1 a.2]; simp)).1
    have hG : t.G ∈ Lim F 10 (id ∘ τ) (Submodule.span ℂ {T.δb 0 Y₁, T.δb 0 Y₂}) := by
      have := Submodule.smul_mem _ (y * z' - y' * z₁)⁻¹ (sub_mem (Submodule.smul_mem _ z' hv) (Submodule.smul_mem _ z₁ hw))
      convert this using 1
      rw [eq_inv_smul_iff₀ dt, e, e']; module
    obtain ⟨b, hb, l⟩ := hG
    have Es : T.LeftScalar 3 (T.δb 0 C) := by
      refine ⟨fun A => by rw [← left_apply, ← left_δb lr, left_apply, Cs.1], weight_iff fun y => ?_⟩
      rw [lr.rot_δb, Cs.2 y _ (by simp [Sl2.dg]), inv_dg]
      have y0 : (y : ℂ) ≠ 0 := y.ne_zero
      have e : (y : ℂ)⁻¹ * (y : ℂ) ^ 4 = (y : ℂ) ^ 3 := by field_simp; ring
      simp [Fin.sum_univ_two, smul_smul, e]
    have Ed := (ld.δ_dim 0 8 C Cd).2
    have top : T.δb 0 C ∉ T.dim 8 := fun E8 => by
      obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal id E8 Cn
      exact v0 (f.low v (Frame.scalar_lim h hτ.tendsto_atTop Es l) (Frame.closed_lim h hτ.tendsto_atTop l fun i => by rw [map_smul, sq, smul_zero]))
    obtain ⟨ρ, k, K, hρ, K0, lK⟩ := F.normal (id ∘ τ) Ed Cn
    have tρ : Tendsto ((id ∘ τ) ∘ ρ) atTop atTop := tτ.comp hρ.tendsto_atTop
    obtain ⟨g, hg, v₀, w₀, v0, wt, br⟩ := s.shellG K K0 (Frame.scalar_lim h tρ Es lK) (Frame.closed_lim h tρ lK fun i => by rw
        [map_smul, sq, smul_zero])
    obtain ⟨B, hB, lB⟩ := sh 3 8 10 7 (by norm_num) g hg C Cd ⟨1, by
        rw [show ((-1 : SL), (-1 : SL)) = ((-1 : SL), 1) * (1, -1) by simp, map_mul, Module.End.mul_apply, Cs.2 (-1) (-1) (by
          ext i j; fin_cases i <;> fin_cases j <;> simp), map_smul, Cs.1]
        norm_num⟩
      Cn (ratio z Cd top) ((id ∘ τ) ∘ ρ) k (b ∘ ρ) K t.G tρ (fun i => spanc (hb _)) lK (l.comp hρ.tendsto_atTop)
    have a : v₀ ∈ Lim F 8 ((id ∘ τ) ∘ ρ) (Var T 7) := by
      have := sub_mem (show _ ∈ Lim F 8 ((id ∘ τ) ∘ ρ) (Var T 7) from ⟨_, fun i => ⟨B i, hB i, rfl⟩, lB⟩) (im_lim h tρ w₀)
      rwa [br, add_sub_cancel_right] at this
    refine v0 (wl M T F h sp ro 8 _ (Var T 7) tρ ?_ (fun w z V hV => var_rot lr ro _ z hV) (-3) 1 (fun V hV wV => ?_) v₀ a wt)
    · rintro _ ⟨Y, hY, rfl⟩; exact (ld.δ_dim 0 7 Y hY).2
    · obtain ⟨Y, hY, wY, rfl⟩ := vw T sp ro lr 7 _ _ V hV wV
      rw [cnt (by norm_num) hY wY, map_zero]
  -- the shell around the variation of a field of dimension four
  obtain ⟨Z, Zd, Z0, wZ⟩ : ∃ Z ∈ T.dim 8, Z ≠ 0 ∧ TW T 3 1 Z := by
    refine by_contra fun hn => ?_
    push_neg at hn
    obtain ⟨a, a0, wa⟩ := s.eight
    obtain ⟨e, he⟩ := h.same 8
    refine hn (e.symm a : T.dim 8) (Subtype.coe_prop _) (by simpa using a0) fun x y => ?_
    have := he (Sl2.dg x, Sl2.dg y) (e.symm a) ⟨_, ro.rot_dim _ 8 _ (Subtype.coe_prop _)⟩ rfl
    rw [e.apply_symm_apply, wa x y] at this
    have := congrArg e.symm this
    rw [e.symm_apply_apply, map_smul] at this
    exact congrArg Subtype.val this
  have wE : TW T 3 0 (T.δb 0 Z) := by simpa using tw_db lr wZ
  have Zn : T.δb 0 Z ≠ 0 := fun c => Z0 (cl (n := 7) (by norm_num) (by norm_num) Zd c wZ)
  have top : T.δb 0 Z ∉ T.dim 8 := fun E8 => by
    obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal id E8 Zn
    exact v0 (s.none8 v (Frame.closed_lim h hτ.tendsto_atTop l fun i => by rw [map_smul, sq, smul_zero])
      (mw_lim h hτ.tendsto_atTop l fun i a b => by rw [map_smul, wE, smul_comm]))
  obtain ⟨ρ, k, K, hρ, K0, lK⟩ := F.normal (id ∘ τ) (ld.δ_dim 0 8 Z Zd).2 Zn
  have tρ : Tendsto ((id ∘ τ) ∘ ρ) atTop atTop := tτ.comp hρ.tendsto_atTop
  obtain ⟨c, rfl⟩ := s.nine K (Frame.closed_lim h tρ lK fun i => by rw [map_smul, sq, smul_zero])
      (mw_lim h tρ lK fun i a b => by rw [map_smul, wE, smul_comm])
  have c0 : c ≠ 0 := fun h => K0 (by rw [h, zero_smul])
  obtain ⟨g, hg, c', c0', br⟩ := s.shellU
  obtain ⟨b, hb, l⟩ := hv
  obtain ⟨B, hB, lB⟩ := sh 1 8 10 11 (by norm_num) g hg Z Zd ⟨1, by
      have := wZ (-1) (-1)
      rw [show Sl2.dg (-1) = (-1 : SL) by ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.dg]] at this
      rw [this]; congr 1; norm_num [zpow_ofNat, Units.val_neg]⟩
    Zn (ratio z Zd top) ((id ∘ τ) ∘ ρ) k (b ∘ ρ) _ v tρ (fun i => spanc (hb _)) lK (l.comp hρ.tendsto_atTop)
  refine ⟨_, tρ, ?_⟩
  obtain ⟨w', br⟩ := br x y z'
  have a : M.br g 9 10 12 (c • t.K) v ∈ Lim F 12 ((id ∘ τ) ∘ ρ) (Var T 11) := ⟨_, fun i => ⟨B i, hB i, rfl⟩, lB⟩
  rw [map_smul, LinearMap.smul_apply, ev, br] at a
  have := (add_mem_cancel_right (im_lim h tρ w')).1 ((Submodule.smul_mem_iff _ c0).1 a)
  exact (Submodule.smul_mem_iff _ (mul_ne_zero c0' x0)).1 this

/-! ## The scalars -/

/-- **`ScalarStep M` from the finite facts.** -/
theorem stepOf (vw : VarWt) (lw : Lowest) (wl : WeightLim) (ml : MeanLim) (pr : Primitive) (f : FreeFacts M) {t : Table M} (s : ScalarFacts M t) :
    ScalarStep M := by
  rintro T sp ro ld lr mu an - square ⟨F, h, z, sh⟩ V hV sV cV
  have sq (W : T.L) : T.δb 0 (T.δb 0 W) = 0 := by
    have : (2 : ℂ) • T.δb 0 (T.δb 0 W) = 0 := by rw [two_smul, lr.anti]
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨-, χ, hd, hs, hh, hn⟩ := spins ⟨F, h⟩ f ro
  have wχ (z : ℂˣ) : T.rot (1, Sl2.dg z) χ = (z : ℂ) ^ 3 • χ := hs.2 _ _ (by simp [Sl2.dg])
  have Cs : T.LeftScalar 4 (T.δb 1 χ) := by
    refine ⟨fun A => ?_, weight_iff fun z => ?_⟩
    · rw [lr.rot_δb, hs.1, inv_one]; simp [Fin.sum_univ_two]
    · rw [lr.rot_δb, wχ, inv_dg]
      simp [Fin.sum_univ_two, smul_smul]
      ring_nf
  have Cd := (ld.δ_dim 1 7 χ hd).2
  obtain ⟨σ, tσ, hS2⟩ := square_lim vw lw wl f s sp ro ld lr F h z sh Cd Cs (square _ Cd Cs hn)
  suffices hB : V ∈ Var T 11 ⊔ Submodule.span ℂ {T.φ} by
    obtain ⟨W, hW, x, hx, e⟩ := Submodule.mem_sup.1 hB
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨Y, hY, sY, eY⟩ := pr T sp ro lr 11 W hW fun g => by
      rw [eq_sub_of_add_eq e, map_sub, map_smul, sV, (mu.φ_scalar g).1]
    exact ⟨a, Y, hY, sY, by rw [← eY, add_comm]; exact e.symm⟩
  by_contra hn
  have φ0 : T.φ ≠ 0 := fun e => mu.F_ne (by simp [GoT.Theory.F, GoT.Theory.lam, e])
  obtain ⟨τ, k, w, hτ, w0, lw⟩ := F.normal σ mu.φ_dim.1 φ0
  have tτ : Tendsto (σ ∘ τ) atTop atTop := tσ.comp hτ.tendsto_atTop
  obtain ⟨a, ea⟩ := s.six w (Frame.closed_lim h tτ lw fun i => by rw [map_smul, (mu.chiral 0).1, smul_zero])
    ⟨fun A => (h.rot _ _ _ _ _ tτ lw).unique (lw.congr fun i => by rw [map_smul, (mu.φ_scalar _).1]),
     fun z => by rw [pow_zero, one_smul]; exact (h.rot _ _ _ _ _ tτ lw).unique (lw.congr fun i => by rw [map_smul, (mu.φ_scalar _).1])⟩
  have a0 : a ≠ 0 := fun h => w0 (by rw [ea, h, zero_smul])
  have hS : t.S ∈ Lim F 6 (σ ∘ τ) (Submodule.span ℂ {T.φ}) := by
    rw [← Submodule.smul_mem_iff _ a0, ← ea]
    exact ⟨_, fun i => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), lw⟩
  obtain ⟨ρ, x, b, v, hρ, v1, hb, lv, orth⟩ := F.extremal (σ ∘ τ) hV _ hn
  have tρ : Tendsto ((σ ∘ τ) ∘ ρ) atTop atTop := tτ.comp hρ.tendsto_atTop
  have BV {W : T.L} (hW : W ∈ Var T 11 ⊔ Submodule.span ℂ {T.φ}) : T.δb 0 W = 0 ∧ ∀ A z, T.rot (A, Sl2.dg z) W - W ∈ Var T 11 ⊔ Submodule.span ℂ
      {T.φ} := by
    obtain ⟨X, hX, y, hy, rfl⟩ := Submodule.mem_sup.1 hW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨?_, fun A z => sub_mem ?_ hW⟩
    · obtain ⟨Y, -, rfl⟩ := hX
      rw [map_add, sq, map_smul, (mu.chiral 0).1, smul_zero, add_zero]
    · rw [map_add, map_smul, (mu.φ_scalar _).1]
      exact Submodule.add_mem_sup (var_rot lr ro A z hX) hy
  set L := Lim F 12 ((σ ∘ τ) ∘ ρ) (Var T 11 ⊔ Submodule.span ℂ {T.φ}) with hL
  have cL {y : M.X 12} (hy : y ∈ L) : M.δb 12 0 y = 0 := by
    obtain ⟨d, hd, l⟩ := hy; exact Frame.closed_lim h tρ l fun i => (BV (hd i)).1
  have cv : M.δb 12 0 v = 0 := Frame.closed_lim h tρ lv fun i => by rw [map_add, map_smul, cV, smul_zero, zero_add, (BV (hb i)).1]
  obtain ⟨v', hv', sv'⟩ := ml M T F h sp ro 12 L v fun A z =>
    ⟨_, fun i => (BV (hb i)).2 A z, ((h.rot (A, Sl2.dg z) _ _ _ _ tρ lv).sub lv).congr fun i => by rw [map_add, map_smul, sV]; abel⟩
  obtain ⟨p, q, y, e⟩ := s.twelve v' (by rw [← sub_add_cancel v' v, map_add, cL hv', cv, add_zero]) sv'
  have m' : v' ∈ L := by
    rw [e]
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)) (lim_mono le_sup_left (im_lim h tρ y))
    · exact lim_mono le_sup_right (lim_lift sp (lim_comp hρ.tendsto_atTop hS))
    · exact lim_mono le_sup_left (lim_comp hρ.tendsto_atTop (lim_comp hτ.tendsto_atTop hS2))
  obtain ⟨d, hd, l⟩ := (Submodule.sub_mem_iff_right L m').1 hv'
  have := orth d v hd l
  rw [inner_self_eq_zero] at this
  simp [this] at v1

end Recon.Free
