import Recon.Stmt.Anomaly

/-!
# `SquareNotClosed` from the frame at short distance

The idea is that of [OA `overlap_curl_identity_dec27.md`, §§2-5]: if `Q̄_- B = 0`, the shell around `B` with the current is a variation, but its free limit is not one.
Here the shell is the clause `Shell` of `ShortDistanceFrame`, with `S = Q̄_+ R_{1+}` and `E = Q̄_- S`, which is not zero because of the anomaly.

**No circle.** A proof of `ShortDistanceFrame` must not use the curl identity or this theorem.
-/

noncomputable section

open scoped Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Square

variable {M : Free} {T : Theory}

theorem right_poly (ro : LabelRotations T) : Sl2.Poly (T.rot.comp (MonoidHom.inr SL2 SL2)) := fun V ℓ => by
  obtain ⟨p, hp⟩ := ro.rot_poly V ℓ
  refine ⟨MvPolynomial.bind₁ (fun i : Bool × Fin 2 × Fin 2 => if i.1 then MvPolynomial.C ((1 : SL2).1 i.2.1 i.2.2) else MvPolynomial.X i.2) p, fun A => ?_⟩
  change ℓ (T.rot (1, A) V) = _
  rw [hp]
  change _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval₂ _ _ p = MvPolynomial.eval₂ _ _ p
  congr 1
  funext i
  rcases i with ⟨b, j, k⟩
  cases b <;> simp

theorem sq (lr : LabelRules T) (α : Fin 2) (W : T.L) : T.δb α (T.δb α W) = 0 := by
  have : (2 : ℂ) • T.δb α (T.δb α W) = 0 := by rw [two_smul, lr.anti]
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- Limits of weight vectors have the same weight. -/
theorem weight_lim {F : Frame M T} (h : F.Free3) {N : ℕ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {V : T.L} {t : ℕ → ℂ} {v : M.X N}
    (l : F.To N σ (fun i => t i • V) v) {g : SL2 × SL2} {c : ℂ} (e : T.rot g V = c • V) : M.rot N g v = c • v :=
  (h.rot g N σ _ _ hσ l).unique ((l.smul c).congr fun i => by rw [map_smul, e, smul_comm])

/-- Polynomials of a rotation pass to the limit. -/
theorem poly_lim {F : Frame M T} (h : F.Free3) {N : ℕ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {u : ℕ → T.L} {v : M.X N}
    (l : F.To N σ u v) (g : SL2 × SL2) (p : Polynomial ℂ) :
    F.To N σ (fun i => Polynomial.aeval (T.rot g) p (u i)) (Polynomial.aeval (M.rot N g) p v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, LinearMap.add_apply] using hp.add hq
  | monomial n a =>
    have : F.To N σ (fun i => (T.rot g ^ n) (u i)) ((M.rot N g ^ n) v) := by
      induction n with
      | zero => simpa using l
      | succ n ih => simpa only [pow_succ', Module.End.mul_apply] using h.rot g N σ _ _ hσ ih
    simpa only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply] using this.smul a

/-- If dimension `n` has no field of right weight three, no limit of variations of such fields has right weight two. -/
theorem no_weight {F : Frame M T} (h : F.Free3) (sp : LabelSpaces T) (ro : LabelRotations T) (lr : LabelRules T) {n : ℕ}
    (none : ∀ V ∈ T.dim n, (∀ z : ℂˣ, T.rot (1, Sl2.dg z) V = (z : ℂ) ^ 3 • V) → V = 0)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {B : ℕ → T.L} (hB : ∀ i, B i ∈ T.dim n) {x : M.X (n + 1)}
    (l : F.To (n + 1) σ (fun i => T.δb 0 (B i)) x) (w : ∀ z : ℂˣ, M.rot (n + 1) (1, Sl2.dg z) x = (z : ℂ) ^ 2 • x) : x = 0 := by
  haveI := sp.dim_finite n
  let y : ℂˣ := Units.mk0 2 two_ne_zero
  let R : Module.End ℂ T.L := T.rot (1, Sl2.dg y)
  have Rq (V : T.L) : R (T.δb 0 V) = (2 : ℂ)⁻¹ • T.δb 0 (R V) := by
    change T.rot _ _ = _ • T.δb 0 (T.rot _ _)
    rw [lr.rot_δb, inv_dg]; simp [Fin.sum_univ_two, y]
  -- the rotation has no eigenvalue 8 on `dim n`
  have e8 : ∀ V ∈ T.dim n, R V = (8 : ℂ) • V → V = 0 := by
    intro V hV e
    obtain ⟨J, X, hX, eX⟩ := Sl2.laurent (W := T.dim n) (right_poly ro) (fun A W hW => ro.rot_dim _ _ _ hW) hV 1 1
    simp only [one_mul, mul_one] at eX
    replace eX (z : ℂˣ) : T.rot (1, Sl2.dg z) V = ∑ k ∈ J, ((z ^ k : ℂˣ) : ℂ) • X k := eX z
    have z8 : ∀ k ∈ J, (((y ^ k : ℂˣ) : ℂ) - 8) • X k = 0 := by
      refine Sl2.zpow_zero (s := J) (Y := fun k => (((y ^ k : ℂˣ) : ℂ) - 8) • X k) fun z => ?_
      have a : T.rot (1, Sl2.dg z) (T.rot (1, Sl2.dg y) V) = T.rot (1, Sl2.dg (z * y)) V := by
        rw [← Module.End.mul_apply, ← map_mul, Sl2.dg_mul]; simp
      rw [show T.rot (1, Sl2.dg y) V = (8 : ℂ) • V from e, map_smul, eX, eX, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a
      rw [← neg_eq_zero, ← a, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_zpow, Units.val_mul]
      module
    refine none V hV fun z => ?_
    have one : V = ∑ k ∈ J, X k := by
      have := eX 1
      rw [Sl2.dg_one, show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one] at this
      simpa using this
    rw [eX]
    conv_rhs => rw [one, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases k3 : k = 3
    · subst k3; norm_cast
    · have : (((y ^ k : ℂˣ) : ℂ) - 8) ≠ 0 := by
        rw [Units.val_zpow_eq_zpow_val, sub_ne_zero]
        intro e
        have a : ((2 : ℝ) ^ k : ℝ) = 2 ^ (3 : ℤ) := by
          have : (((2 : ℝ) ^ k : ℝ) : ℂ) = ((8 : ℝ) : ℂ) := by push_cast; exact e
          rw [Complex.ofReal_inj.1 this]; norm_num
        exact k3 (zpow_right_injective₀ (by norm_num) (by norm_num) a)
      rw [(smul_eq_zero.1 (z8 k hk)).resolve_left this, smul_zero, smul_zero]
  -- so it has no eigenvalue 4 on the variations
  have RD : ∀ V ∈ T.dim n, R V ∈ T.dim n := fun V hV => ro.rot_dim _ _ _ hV
  have onto : ∀ V ∈ T.dim n, ∃ W ∈ T.dim n, R W - (8 : ℂ) • W = V := by
    let D : T.dim n →ₗ[ℂ] T.dim n := R.restrict RD - (8 : ℂ) • LinearMap.id
    have inj : Function.Injective D := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      exact Subtype.ext (e8 m m.2 (sub_eq_zero.1 (congrArg Subtype.val hm)))
    intro V hV
    obtain ⟨W, hW⟩ := LinearMap.injective_iff_surjective.1 inj ⟨V, hV⟩
    exact ⟨W, W.2, congrArg Subtype.val hW⟩
  have RQ : ∀ V ∈ Var T n, R V ∈ Var T n := by
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨(2 : ℂ)⁻¹ • R V, Submodule.smul_mem _ _ (RD V hV), by rw [map_smul, Rq]⟩
  haveI : FiniteDimensional ℂ (Var T n) := by unfold Var; infer_instance
  let R' : Module.End ℂ (Var T n) := R.restrict RQ
  have inj : ∀ v : Var T n, R' v = (4 : ℂ) • v → v = 0 := by
    let D : Var T n →ₗ[ℂ] Var T n := R' - (4 : ℂ) • LinearMap.id
    have sur : Function.Surjective D := by
      rintro ⟨_, V, hV, rfl⟩
      obtain ⟨W, hW, e⟩ := onto V hV
      refine ⟨⟨T.δb 0 ((2 : ℂ) • W), _, Submodule.smul_mem _ _ hW, rfl⟩, Subtype.ext ?_⟩
      change R (T.δb 0 ((2 : ℂ) • W)) - (4 : ℂ) • T.δb 0 ((2 : ℂ) • W) = T.δb 0 V
      rw [Rq, ← e]
      simp only [map_smul, map_sub]
      module
    have := LinearMap.injective_iff_surjective.2 sur
    intro v hv
    refine this ?_
    rw [map_zero]
    change R' v - (4 : ℂ) • v = 0
    rw [hv, sub_self]
  let p := minpoly ℂ R'
  have p4 : p.eval 4 ≠ 0 := fun hp => by
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_isRoot.2 (show (minpoly ℂ R').IsRoot 4 from hp)).exists_hasEigenvector
    exact hv.2 (inj v (Module.End.mem_eigenspace_iff.1 hv.1))
  have coe (q : Polynomial ℂ) (v : Var T n) : ((Polynomial.aeval R' q v : Var T n) : T.L) = Polynomial.aeval R q (v : T.L) := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial k a =>
      have : (((R' ^ k) v : Var T n) : T.L) = (R ^ k) (v : T.L) := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, this]
  have lim := (poly_lim h hσ l (1, Sl2.dg y) p).congr (u' := fun _ => 0) fun i => by
    have := coe p ⟨T.δb 0 (B i), B i, hB i, rfl⟩
    rw [minpoly.aeval] at this
    simpa using this.symm
  by_contra x0
  have ev : Module.End.HasEigenvector (M.rot (n + 1) (1, Sl2.dg y)) 4 x := ⟨Module.End.mem_eigenspace_iff.2 (by rw [w]; norm_num [y]), x0⟩
  have := lim.unique Frame.To.zero
  rw [Module.End.aeval_apply_of_hasEigenvector ev] at this
  exact (smul_ne_zero p4 x0) this

/-- **`Q̄_- B ≠ 0`**, for one theory with a frame. -/
theorem square (F : Frame M T) (h : F.Free3) (z : F.Sizes) (sh : F.Shell) (f : AnomalyFacts M)
    (sp : LabelSpaces T) (ro : LabelRotations T) (ld : ∀ α n, ∀ V ∈ T.dim n, T.δ α V ∈ T.dim (n + 1) ∧ T.δb α V ∈ T.dim (n + 1)) (lr : LabelRules T) (m : Multiplet T) (an : Anomaly T)
    {B : T.L} (hB : B ∈ T.dim 8) (Bs : T.LeftScalar 4 B) (B0 : B ≠ 0) : T.δb 0 B ≠ 0 := by
  intro qB
  let r (k : Fin 2) : T.L := T.bi T.R 1 k
  have rd k : r k ∈ T.dim 6 := Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (m.R_dim μ)
  let S := T.δb 1 (r 1)
  let L := T.δb 0 (r 1) - T.δb 1 (r 0)
  have Sd : S ∈ T.dim 7 := (ld 1 6 _ (rd 1)).2
  have Ld : L ∈ T.dim 7 := sub_mem (ld 0 6 _ (rd 1)).2 (ld 1 6 _ (rd 0)).2
  -- the anomaly: `L` is a multiple of `λ_1`
  have L0 : L ≠ 0 := by
    have e : L = (2 * T.rb / 3 * epsd 0 1) • T.lam 1 := by
      have a := m.δbR 0 1 1
      have b := m.δbR 1 1 0
      have c := m.Jb_trace 0 1 1
      simp only [L, r, a, b]
      rw [sub_eq_iff_eq_add] at c
      rw [c, show epsd 1 0 = -epsd 0 1 by simp [epsd, eps]]
      module
    have l0 : T.lam 1 ≠ 0 := fun e => m.F_ne (by simp [Theory.F, e])
    rw [e]
    exact smul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero an.rb_ne) three_ne_zero) (by simp [epsd, eps])) l0
  have rR (A B : SL2) (k : Fin 2) : T.rot (A, B) (r k) = ∑ a, ∑ b, ((A⁻¹).1 1 a * (B⁻¹).1 k b) • T.bi T.R a b := m.R_vector A B 1 k
  have rrB (B : SL2) (k : Fin 2) : T.rot (1, B) (r k) = ∑ b, (B⁻¹).1 k b • r b := by
    rw [rR]; simp [Fin.sum_univ_two, r]
  have rrA (z : ℂˣ) (k : Fin 2) : T.rot (Sl2.dg z, 1) (r k) = (z : ℂ) • r k := by
    rw [rR, inv_dg]; fin_cases k <;> simp [Fin.sum_univ_two, r]
  have rrU (t : ℂ) (k : Fin 2) : T.rot (Sl2.up t, 1) (r k) = r k := by
    rw [rR, inv_up]; fin_cases k <;> simp [Fin.sum_univ_two, r]
  have dA (A : SL2) α V : T.rot (A, 1) (T.δb α V) = T.δb α (T.rot (A, 1) V) := by
    rw [lr.rot_δb, inv_one]; fin_cases α <;> simp [Fin.sum_univ_two]
  have LB (B : SL2) : T.rot (1, B) L = L := by
    have d : (B⁻¹).1 0 0 * (B⁻¹).1 1 1 - (B⁻¹).1 0 1 * (B⁻¹).1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact (B⁻¹).2
    simp only [L, map_sub, lr.rot_δb, rrB, Fin.sum_univ_two, map_add, map_smul]
    calc _ = ((B⁻¹).1 0 0 * (B⁻¹).1 1 1 - (B⁻¹).1 0 1 * (B⁻¹).1 1 0) • (T.δb 0 (r 1) - T.δb 1 (r 0)) := by module
      _ = _ := by rw [d, one_smul]
  have LA (z : ℂˣ) : T.rot (Sl2.dg z, 1) L = (z : ℂ) • L := by simp only [L, map_sub, dA, rrA, map_smul, smul_sub]
  have LE : T.δb 1 L = -T.δb 0 S := by
    simp only [L, S, map_sub, sq lr, sub_zero]
    exact eq_neg_of_add_eq_zero_left (lr.anti 1 0 _)
  -- so the descendant `E = Q̄_- S` is not zero
  have E0 : T.δb 0 S ≠ 0 := fun e => by
    obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal id Ld L0
    have hσ := hτ.tendsto_atTop
    refine v0 (f.live v (fun B => ?_) (fun z => weight_lim h hσ l (LA z)) (Frame.closed_lim h hσ l fun i => by rw [map_smul, LE, e, neg_zero, smul_zero]))
    simpa using weight_lim h hσ l (c := 1) (by rw [LB, one_smul])
  have Ed : T.δb 0 S ∈ T.dim 8 := (ld 0 7 S Sd).2
  have EA (z : ℂˣ) : T.rot (Sl2.dg z, 1) (T.δb 0 S) = (z : ℂ) • T.δb 0 S := by simp only [S, dA, rrA, map_smul]
  have EU (t : ℂ) : T.rot (Sl2.up t, 1) (T.δb 0 S) = T.δb 0 S := by simp only [S, dA, rrU]
  have EB (z : ℂˣ) : T.rot (1, Sl2.dg z) (T.δb 0 S) = (z : ℂ) • T.δb 0 S := by
    have z0 : (z : ℂ) ≠ 0 := z.ne_zero
    simp only [S, lr.rot_δb, rrB, inv_dg, Fin.sum_univ_two, map_smul, map_add]
    simp [smul_smul, z0]
  have top : T.δb 0 S ∉ T.dim 7 := fun E7 => by
    obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal id E7 E0
    have hσ := hτ.tendsto_atTop
    exact v0 (f.low v ⟨fun z => weight_lim h hσ l (EA z), fun z => weight_lim h hσ l (EB z)⟩
      (Frame.closed_lim h hσ l fun i => by rw [map_smul, sq lr, smul_zero]))
  have ratio : ∃ C : ℝ, ∀ i (S' : T.dim 7) (E' : T.dim (7 + 1)), (S' : T.L) = S → (E' : T.L) = T.δb 0 S →
      ‖F.J 7 i S'‖ ≤ C * F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) * ‖F.J (7 + 1) i E'‖ := by
    obtain ⟨C₁, h₁⟩ := z.up 7 ⟨S, Sd⟩
    obtain ⟨ℓ, l1, l0⟩ : ∃ ℓ : T.L →ₗ[ℂ] ℂ, ℓ (T.δb 0 S) = 1 ∧ ∀ V ∈ T.dim 7, ℓ V = 0 := by
      have q0 : (T.dim 7).mkQ (T.δb 0 S) ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using top
      obtain ⟨g, hg⟩ : ∃ g : (T.L ⧸ T.dim 7) →ₗ[ℂ] ℂ, g ((T.dim 7).mkQ (T.δb 0 S)) ≠ 0 := by
        by_contra hh; push_neg at hh; exact q0 (Sl2.dual_zero hh)
      refine ⟨(g ((T.dim 7).mkQ (T.δb 0 S)))⁻¹ • g ∘ₗ (T.dim 7).mkQ, inv_mul_cancel₀ hg, fun V hV => ?_⟩
      have : (T.dim 7).mkQ V = 0 := (Submodule.Quotient.mk_eq_zero _).2 hV
      rw [LinearMap.smul_apply, LinearMap.comp_apply, this, map_zero, smul_zero]
    obtain ⟨C₂, h₂⟩ := z.down 7 ℓ l0
    refine ⟨|C₁| * |C₂|, fun i S' E' e1 e2 => ?_⟩
    have r0 : 0 < F.r i := lt_of_lt_of_le one_pos (z.r_pos i)
    have a : ‖F.J 7 i S'‖ ≤ |C₁| * F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) := by
      have : S' = ⟨S, Sd⟩ := Subtype.ext e1
      rw [this]
      refine (h₁ i).trans ?_
      norm_num
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have b : 1 ≤ |C₂| * F.r i ^ (2 / 100 : ℝ) * ‖F.J (7 + 1) i E'‖ := by
      have := h₂ i (F.J (7 + 1) i E')
      rw [LinearEquiv.symm_apply_apply, e2, l1, norm_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      norm_num
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have p : F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) = F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) * F.r i ^ (2 / 100 : ℝ) := by
      rw [← Real.rpow_add r0]; norm_num
    calc ‖F.J 7 i S'‖ ≤ |C₁| * F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) * 1 := by rw [mul_one]; exact a
      _ ≤ |C₁| * F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) * (|C₂| * F.r i ^ (2 / 100 : ℝ) * ‖F.J (7 + 1) i E'‖) := by gcongr
      _ = _ := by rw [p]; ring
  -- a subsequence on which `E` and `B` converge
  obtain ⟨τ, t, v, hτ, v0, lv⟩ := F.normal id Ed E0
  obtain ⟨ρ, s, w, hρ, w0, lw⟩ := F.normal τ hB B0
  have hτ' : Tendsto τ atTop atTop := hτ.tendsto_atTop
  have hσ : Tendsto (τ ∘ ρ) atTop atTop := (hτ.comp hρ).tendsto_atTop
  obtain ⟨g, hg, br0, brw⟩ := f.shell v v0 ⟨fun z => weight_lim h hτ' lv (EA z), fun z => weight_lim h hτ' lv (EB z)⟩
    (fun t => by simpa using weight_lim h hτ' lv (c := 1) (by rw [EU, one_smul]))
    (Frame.closed_lim h hτ' lv fun i => by rw [map_smul, sq lr, smul_zero]) w w0 (Frame.scalar_lim h hσ Bs lw)
  have par : ∃ p : ℂ, T.rot (-1, -1) S = p • S := by
    have e : ((-1 : SL2), (-1 : SL2)) = (Sl2.dg (-1), 1) * (1, Sl2.dg (-1)) := by
      have : Sl2.dg (-1) = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.dg]
      rw [this]; simp
    refine ⟨-1, ?_⟩
    rw [e, map_mul, Module.End.mul_apply]
    simp only [S, lr.rot_δb, rrB, dA, rrA, inv_dg, Fin.sum_univ_two, map_smul, map_add]
    simp
  obtain ⟨b, hb, lb⟩ := sh 2 7 8 6 (by norm_num) g hg S Sd par E0 ratio (τ ∘ ρ) (t ∘ ρ) (fun i => s i • B) v w hσ
    (fun i => by rw [map_smul, qB, smul_zero]) (lv.comp hρ.tendsto_atTop) lw
  refine br0 (no_weight h sp ro lr (fun V hV e => ?_) hσ hb lb brw)
  obtain ⟨e6, he⟩ := h.same 6
  have := f.three (e6 ⟨V, hV⟩) fun z => by
    rw [← he (1, Sl2.dg z) ⟨V, hV⟩ ((z : ℂ) ^ 3 • ⟨V, hV⟩) (e z).symm, map_smul]
  have := (LinearEquiv.map_eq_zero_iff e6).1 this
  exact congrArg Subtype.val this

end Square

/-- A variation raises the dimension by at most `1/2`. It is part of `Supercharges`; the names give it (`dims_of_names`), so nothing about the charges as operators is needed. -/
def DimUp (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∀ α n, ∀ V ∈ (P.limit s).T.dim n,
  (P.limit s).T.δ α V ∈ (P.limit s).T.dim (n + 1) ∧ (P.limit s).T.δb α V ∈ (P.limit s).T.dim (n + 1)

/-- **The leaf `SquareNotClosed` from the core leaf and finite facts.** The other hypotheses stand before it in `Root.lean`, as for `infinitesimalExact`.
A proof of `ShortDistanceFrame` must not use the curl identity. -/
theorem squareNotClosed_of {M : Free} {P : Programme} (core : ShortDistanceFrame M P) (f : AnomalyFacts M)
    (hF : P.FieldOperators) (hL : P.LorentzRestored) (hQ : DimUp P) : SquareNotClosed P := fun s e _ lr m an _ hB Bs B0 =>
  let ⟨F, h, z, sh⟩ := core s e (hL s e).1
  Square.square F h z sh f (hF s).1 (hL s e).1 (hQ s e) lr m an hB Bs B0

end Recon
