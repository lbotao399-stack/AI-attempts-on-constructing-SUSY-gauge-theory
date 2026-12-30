import LatticeDag.Split.Ring.Frame

/-!
# `InfinitesimalExact` from the shell

[OA Chiral ring relation §4]. The closed field is decomposed into left weights. A closed field of a weight that is not zero is a variation
(`exact_of_weight`): otherwise a normalized limit is orthogonal to all limits of variations, but the shell around the curl shows that it is one of them.
-/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag.Ring

namespace LatticeDag.RingSplit

variable {M : Free} {T : Theory}

/-- The left rotations. -/
def left (T : Theory) : SL2 →* Module.End ℂ T.L := T.rot.comp (MonoidHom.inl SL2 SL2)

theorem left_apply (A : SL2) (V : T.L) : left T A V = T.rot (A, 1) V := rfl

theorem left_poly (ro : LabelRotations T) : Sl2.Poly (left T) := fun V ℓ => by
  obtain ⟨p, hp⟩ := ro.rot_poly V ℓ
  refine ⟨MvPolynomial.bind₁ (fun i : Bool × Fin 2 × Fin 2 => if i.1 then MvPolynomial.X i.2 else MvPolynomial.C ((1 : SL2).1 i.2.1 i.2.2)) p, fun A => ?_⟩
  rw [left_apply, hp]
  change _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval₂ _ _ p = MvPolynomial.eval₂ _ _ p
  congr 1
  funext i
  rcases i with ⟨b, j, k⟩
  cases b <;> simp

theorem left_δb (lr : LabelRules T) (A : SL2) (V : T.L) : T.δb 0 (left T A V) = left T A (T.δb 0 V) := by
  rw [left_apply, left_apply, lr.rot_δb, inv_one]
  simp [Fin.sum_univ_two]

/-- The variations of fields of dimension at most `n/2`. -/
def Var (T : Theory) (n : ℕ) : Submodule ℂ T.L := (T.dim n).map (T.δb 0)

theorem var_left (lr : LabelRules T) (ro : LabelRotations T) {n : ℕ} (A : SL2) {V : T.L} (h : V ∈ Var T n) : left T A V ∈ Var T n := by
  obtain ⟨W, hW, rfl⟩ := h
  exact ⟨left T A W, ro.rot_dim _ _ _ hW, left_δb lr A W⟩

/-- **A closed field of a left weight that is not zero is a variation.** `S` is the primitive of the curl. -/
theorem exact_of_weight (F : Frame M T) (h : F.Free3) (z : F.Sizes) (sh : F.Shell) (f : FreeFacts M)
    (sp : LabelSpaces T) (ro : LabelRotations T) (ld : LabelCharges T) (lr : LabelRules T)
    {S : T.L} (Sd : S ∈ T.dim 8) (Ss : T.LeftScalar 4 S) (Sn : T.δb 0 S ≠ 0)
    {n : ℕ} {V : T.L} (hV : V ∈ T.dim (n + 1)) (c : T.δb 0 V = 0) {k : ℤ} (k0 : k ≠ 0) (w : Sl2.Wt (left T) k V) : V ∈ Var T n := by
  have sq (W : T.L) : T.δb 0 (T.δb 0 W) = 0 := by
    have : (2 : ℂ) • T.δb 0 (T.δb 0 W) = 0 := by rw [two_smul, lr.anti]
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have Ed : T.δb 0 S ∈ T.dim 9 := (ld.δ_dim 0 8 S Sd).2
  have Es : T.LeftScalar 3 (T.δb 0 S) := by
    refine ⟨fun A => by rw [← left_apply, ← left_δb lr, left_apply, Ss.1], weight_iff fun y => ?_⟩
    rw [lr.rot_δb, Ss.2 y _ (by simp [Sl2.dg]), inv_dg]
    have y0 : (y : ℂ) ≠ 0 := y.ne_zero
    have e : (y : ℂ)⁻¹ * (y : ℂ) ^ 4 = (y : ℂ) ^ 3 := by field_simp; ring
    simp [Fin.sum_univ_two, smul_smul, e]
  by_contra hn
  -- the curl is not a field of dimension four
  have top : T.δb 0 S ∉ T.dim 8 := fun E8 => by
    obtain ⟨τ, t, v, hτ, v0, l⟩ := F.normal id E8 Sn
    exact v0 (f.low v (Frame.scalar_lim h hτ.tendsto_atTop Es l)
      (Frame.closed_lim h hτ.tendsto_atTop l fun i => by rw [map_smul, sq, smul_zero]))
  -- the bound (8) of the note
  have ratio : ∃ C : ℝ, ∀ i (S' : T.dim 8) (E' : T.dim (8 + 1)), (S' : T.L) = S → (E' : T.L) = T.δb 0 S →
      ‖F.J 8 i S'‖ ≤ C * F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) * ‖F.J (8 + 1) i E'‖ := by
    obtain ⟨C₁, h₁⟩ := z.up 8 ⟨S, Sd⟩
    obtain ⟨ℓ, l1, l0⟩ : ∃ ℓ : T.L →ₗ[ℂ] ℂ, ℓ (T.δb 0 S) = 1 ∧ ∀ V ∈ T.dim 8, ℓ V = 0 := by
      have q0 : (T.dim 8).mkQ (T.δb 0 S) ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using top
      obtain ⟨g, hg⟩ : ∃ g : (T.L ⧸ T.dim 8) →ₗ[ℂ] ℂ, g ((T.dim 8).mkQ (T.δb 0 S)) ≠ 0 := by
        by_contra hh; push_neg at hh; exact q0 (Sl2.dual_zero hh)
      refine ⟨(g ((T.dim 8).mkQ (T.δb 0 S)))⁻¹ • g ∘ₗ (T.dim 8).mkQ, ?_, fun V hV => ?_⟩
      · exact inv_mul_cancel₀ hg
      · have : (T.dim 8).mkQ V = 0 := (Submodule.Quotient.mk_eq_zero _).2 hV
        rw [LinearMap.smul_apply, LinearMap.comp_apply, this, map_zero, smul_zero]
    obtain ⟨C₂, h₂⟩ := z.down 8 ℓ l0
    refine ⟨|C₁| * |C₂|, fun i S' E' e1 e2 => ?_⟩
    have r0 : 0 < F.r i := lt_of_lt_of_le one_pos (z.r_pos i)
    have a : ‖F.J 8 i S'‖ ≤ |C₁| * F.r i ^ (2 / 100 : ℝ) := by
      have : S' = ⟨S, Sd⟩ := Subtype.ext e1
      rw [this]
      refine (h₁ i).trans ?_
      norm_num
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have b : 1 ≤ |C₂| * F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) * ‖F.J (8 + 1) i E'‖ := by
      have := h₂ i (F.J (8 + 1) i E')
      rw [LinearEquiv.symm_apply_apply, e2, l1, norm_one] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      norm_num
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have p : F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) = F.r i ^ (2 / 100 : ℝ) * F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) := by
      rw [← Real.rpow_add r0]; norm_num
    calc ‖F.J 8 i S'‖ ≤ |C₁| * F.r i ^ (2 / 100 : ℝ) * 1 := by rw [mul_one]; exact a
      _ ≤ |C₁| * F.r i ^ (2 / 100 : ℝ) * (|C₂| * F.r i ^ (-(1 / 2) + 2 / 100 : ℝ) * ‖F.J (8 + 1) i E'‖) := by gcongr
      _ = _ := by rw [p]; ring
  -- a subsequence on which the curl converges, then one for `V`
  obtain ⟨τ, t, K, hτ, K0, lK⟩ := F.normal id Ed Sn
  obtain ⟨g, hg, κ, κ0, turn⟩ := f.turn K K0 (Frame.scalar_lim h hτ.tendsto_atTop Es lK)
    (Frame.closed_lim h hτ.tendsto_atTop lK fun i => by rw [map_smul, sq, smul_zero])
  obtain ⟨ρ, s, b, v, hρ, v1, hb, lv, orth⟩ := F.extremal τ hV (Var T n) hn
  have hσ : Tendsto (τ ∘ ρ) atTop atTop := (hτ.comp hρ).tendsto_atTop
  let L : Submodule ℂ (M.X (n + 1)) :=
    { carrier := {x | ∃ b' : ℕ → T.L, (∀ i, b' i ∈ Var T n) ∧ F.To (n + 1) (τ ∘ ρ) b' x}
      add_mem' := fun ⟨a, ha, la⟩ ⟨b, hb, lb⟩ => ⟨_, fun i => add_mem (ha i) (hb i), la.add lb⟩
      zero_mem' := ⟨_, fun _ => zero_mem _, Frame.To.zero⟩
      smul_mem' := fun c x ⟨a, ha, la⟩ => ⟨_, fun i => Submodule.smul_mem _ c (ha i), la.smul c⟩ }
  have out : v ∉ L := fun ⟨b', hb', l⟩ => by
    have := orth b' v hb' l
    rw [inner_self_eq_zero] at this
    simp [this] at v1
  have im (x : M.X n) : M.δb n 0 x ∈ L := by
    refine ⟨_, fun i => ?_, h.δb 0 n (τ ∘ ρ) _ x hσ (F.lift n (τ ∘ ρ) x)⟩
    exact Submodule.smul_mem _ _ ⟨_, Subtype.coe_prop _, rfl⟩
  let u (i : ℕ) : T.L := s i • V + b i
  have cb {W : T.L} (hW : W ∈ Var T n) : T.δb 0 W = 0 := by obtain ⟨Y, -, rfl⟩ := hW; exact sq Y
  have cu i : T.δb 0 (u i) = 0 := by simp only [u, map_add, map_smul, c, cb (hb i), smul_zero, add_zero]
  -- the limit has weight `k` modulo limits of variations
  have wk (y : ℂˣ) : M.rot (n + 1) (Sl2.dg y, 1) v - ((y ^ k : ℂˣ) : ℂ) • v ∈ L := by
    refine ⟨fun i => left T (Sl2.dg y) (b i) - ((y ^ k : ℂˣ) : ℂ) • b i, fun i =>
      sub_mem (var_left lr ro _ (hb i)) (Submodule.smul_mem _ _ (hb i)), ((h.rot (Sl2.dg y, 1) _ _ _ _ hσ lv).sub (lv.smul _)).congr fun i => ?_⟩
    have e : T.rot (Sl2.dg y, 1) V = ((y ^ k : ℂˣ) : ℂ) • V := w y
    simp only [map_add, map_smul, e, left_apply]
    module
  -- the weights of the limit
  haveI := sp.dim_finite (n + 1)
  obtain ⟨e, he⟩ := h.same (n + 1)
  obtain ⟨J, X, hX, eX⟩ := Sl2.laurent (W := T.dim (n + 1)) (left_poly ro) (fun A W hW => ro.rot_dim _ _ _ hW) (Subtype.coe_prop (e.symm v)) 1 1
  simp only [one_mul, mul_one] at eX
  let Y (j : ℤ) : M.X (n + 1) := e ⟨X j, hX j⟩
  have dec (y : ℂˣ) : M.rot (n + 1) (Sl2.dg y, 1) v = ∑ j ∈ J, ((y ^ j : ℂˣ) : ℂ) • Y j := by
    have a := he (Sl2.dg y, 1) (e.symm v) (∑ j ∈ J, ((y ^ j : ℂˣ) : ℂ) • ⟨X j, hX j⟩) (by
      rw [← left_apply, eX]; simp)
    rw [e.apply_symm_apply] at a
    rw [← a, map_sum]
    simp only [map_smul, Y]
  have comp (y y' : ℂˣ) : M.rot (n + 1) (Sl2.dg y, 1) (M.rot (n + 1) (Sl2.dg y', 1) v) = M.rot (n + 1) (Sl2.dg (y * y'), 1) v := by
    have a := h.rot (Sl2.dg y, 1) _ _ _ _ hσ (h.rot (Sl2.dg y', 1) _ _ _ _ hσ lv)
    refine (a.congr fun i => ?_).unique (h.rot (Sl2.dg (y * y'), 1) _ _ _ _ hσ lv)
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    exact Prod.ext (Sl2.dg_mul y y').symm (one_mul _)
  have one : v = ∑ j ∈ J, Y j := by
    have a := dec 1
    have b := (h.rot (Sl2.dg 1, 1) _ _ _ _ hσ lv).congr (u' := fun i => s i • V + b i) fun i => by
      rw [Sl2.dg_one, show ((1 : SL2), (1 : SL2)) = 1 from rfl, map_one]; rfl
    rw [lv.unique b, a]
    simp
  have wY : ∀ j ∈ J, ∀ y : ℂˣ, M.rot (n + 1) (Sl2.dg y, 1) (Y j) = ((y ^ j : ℂˣ) : ℂ) • Y j := by
    intro j hj y
    rw [← sub_eq_zero]
    refine Sl2.zpow_zero (s := J) (Y := fun j => M.rot (n + 1) (Sl2.dg y, 1) (Y j) - ((y ^ j : ℂˣ) : ℂ) • Y j) (fun y' => ?_) j hj
    have a := comp y y'
    rw [dec y', dec (y * y'), map_sum] at a
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at a
    rw [← a]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_sub, smul_smul, mul_zpow, Units.val_mul, mul_comm ((y ^ j : ℂˣ) : ℂ)]
  have cY : ∀ j ∈ J, M.δb (n + 1) 0 (Y j) = 0 := by
    refine Sl2.zpow_zero (s := J) (Y := fun j => M.δb (n + 1) 0 (Y j)) fun y => ?_
    have a := Frame.closed_lim h (α := 0) hσ (h.rot (Sl2.dg y, 1) _ _ _ _ hσ lv) fun i => by
      rw [← left_apply, left_δb lr, show T.δb 0 (s i • V + b i) = 0 from cu i, map_zero]
    rw [dec, map_sum] at a
    simpa only [map_smul] using a
  -- the shell
  have bracket : M.br g 9 (n + 1) (n + 1) K v ∈ L := by
    obtain ⟨B, hB, lB⟩ := sh 2 8 (n + 1) n (by ring) g hg S Sd ⟨1, by
        rw [show ((-1 : SL2), (-1 : SL2)) = ((-1 : SL2), 1) * (1, -1) by simp, map_mul, Module.End.mul_apply, Ss.2 (-1) (-1) (by
          ext i j; fin_cases i <;> fin_cases j <;> simp), map_smul, Ss.1]
        norm_num⟩
      Sn ratio (τ ∘ ρ) (t ∘ ρ) u K v hσ cu (lK.comp hρ.tendsto_atTop) lv
    exact ⟨_, fun i => ⟨B i, hB i, rfl⟩, lB⟩
  have euler : ∑ j ∈ J, (κ * j) • Y j ∈ L := by
    choose! x hx using fun j (hj : j ∈ J) => turn n j (Y j) (cY j hj) (wY j hj)
    have a : M.br g 9 (n + 1) (n + 1) K v = ∑ j ∈ J, (κ * j) • Y j + ∑ j ∈ J, M.δb n 0 (x j) := by
      conv_lhs => rw [one]
      rw [map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hx
    have b : ∑ j ∈ J, M.δb n 0 (x j) ∈ L := sum_mem fun j _ => im _
    have := sub_mem bracket b
    rwa [a, add_sub_cancel_right] at this
  -- all weights except `k` vanish modulo `L`, and so does `k`
  have zero : ∀ j ∈ insert k J, L.mkQ ((if j ∈ J then Y j else 0) - if j = k then v else 0) = 0 := by
    refine Sl2.zpow_zero fun y => ?_
    have a : L.mkQ (M.rot (n + 1) (Sl2.dg y, 1) v - ((y ^ k : ℂˣ) : ℂ) • v) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (wk y)
    rw [← a, dec]
    simp only [← map_smul, ← map_sum]
    congr 1
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
    congr 1
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert k J)]
  have off : ∀ j ∈ J, j ≠ k → Y j ∈ L := fun j hj ne => by
    have := zero j (Finset.mem_insert_of_mem hj)
    rwa [if_pos hj, if_neg ne, sub_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have at_k := zero k (Finset.mem_insert_self _ _)
  rw [if_pos rfl, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at at_k
  by_cases hk : k ∈ J
  · rw [if_pos hk] at at_k
    have r : ∑ j ∈ J.erase k, (κ * j) • Y j ∈ L := sum_mem fun j hj => Submodule.smul_mem _ _ (off j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    rw [← Finset.add_sum_erase _ _ hk] at euler
    have yk : Y k ∈ L := (Submodule.smul_mem_iff _ (mul_ne_zero κ0 (Int.cast_ne_zero.2 k0))).1 ((add_mem_cancel_right r).1 euler)
    exact out (by simpa using sub_mem yk at_k)
  · rw [if_neg hk, zero_sub] at at_k
    exact out (neg_mem_iff.1 at_k)

/-- **The infinitesimal left rotations of closed fields are variations.** `u` is one of the two one-parameter groups. -/
theorem infinitesimal (sp : LabelSpaces T) (ro : LabelRotations T) (lr : LabelRules T) {n : ℕ}
    (ex : ∀ V ∈ T.dim (n + 1), T.δb 0 V = 0 → ∀ k : ℤ, k ≠ 0 → Sl2.Wt (left T) k V → V ∈ Var T n)
    {u : ℂ → SL2} (a b : M2) (hu : ∀ t, (u t).1 = a + t • b) {e : ℤ} (e0 : e ≠ 0) (tw : ∀ (z : ℂˣ) (t : ℂ), Sl2.dg z * u t = u (((z ^ e : ℂˣ) : ℂ) * t) * Sl2.dg z)
    {V : T.L} (hV : V ∈ T.dim (n + 1)) (c : T.δb 0 V = 0) :
    ∃ W ∈ T.dim n, ∀ ℓ : T.L →ₗ[ℂ] ℂ, HasDerivAt (fun t : ℂ => ℓ (T.rot (u t, 1) V)) (ℓ (T.δb 0 W)) 0 := by
  haveI := sp.dim_finite (n + 1)
  have stable : ∀ A, ∀ v ∈ T.dim (n + 1), left T A v ∈ T.dim (n + 1) := fun A v hv => ro.rot_dim _ _ _ hv
  -- one weight
  have key : ∀ (k : ℤ) (X : T.L), X ∈ T.dim (n + 1) → T.δb 0 X = 0 → Sl2.Wt (left T) k X →
      ∃ Y ∈ Var T n, ∀ ℓ : T.L →ₗ[ℂ] ℂ, HasDerivAt (fun t : ℂ => ℓ (left T (u t) X)) (ℓ Y) 0 := by
    intro k X hX cX wX
    obtain ⟨s, Z, hZ, eZ⟩ := Sl2.taylor (left_poly ro) stable hX u a b hu
    let Y := if 1 ∈ s then Z 1 else 0
    refine ⟨Y, ?_, fun ℓ => ?_⟩
    swap
    · simp only [eZ, map_sum, map_smul, smul_eq_mul]
      have d := HasDerivAt.sum (u := s) (A := fun (m : ℕ) (t : ℂ) => t ^ m * ℓ (Z m)) (A' := fun m => ((m : ℂ) * 0 ^ (m - 1)) * ℓ (Z m)) (x := 0)
        fun m _ => (hasDerivAt_pow m (0 : ℂ)).mul_const _
      convert d using 1
      · have : ∀ m ∈ s, ((m : ℂ) * 0 ^ (m - 1)) * ℓ (Z m) = if m = 1 then ℓ (Z 1) else 0 := by
          intro m _
          rcases m with - | - | m
          · simp
          · simp
          · simp
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp only [Y]; split_ifs <;> simp
    simp only [Y]
    split_ifs with h1
    swap
    · exact zero_mem _
    have cZ : T.δb 0 (Z 1) = 0 := by
      refine Sl2.pow_zero' (s := s) (Y := fun m => T.δb 0 (Z m)) (fun z => ?_) 1 h1
      have := left_δb lr (u z) X
      rw [cX, map_zero, eZ, map_sum] at this
      simpa only [map_smul] using this
    have wZ : Sl2.Wt (left T) (k + e) (Z 1) := by
      intro z
      rw [← sub_eq_zero]
      refine Sl2.pow_zero' (s := s) (Y := fun m => left T (Sl2.dg z) (Z m) - ((z ^ (k + e * m) : ℂˣ) : ℂ) • Z m) (fun t => ?_) 1 h1 |> fun h => by simpa using h
      have a1 : left T (Sl2.dg z) (left T (u t) X) = left T (u (((z ^ e : ℂˣ) : ℂ) * t)) (left T (Sl2.dg z) X) := by
        rw [← Module.End.mul_apply, ← map_mul, tw, map_mul]; rfl
      rw [wX z, map_smul, eZ, eZ, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a1
      rw [← a1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, smul_sub, smul_smul, smul_smul, mul_pow, _root_.zpow_add, _root_.zpow_mul]
      push_cast
      rw [zpow_natCast]
      congr 2
      ring
    by_cases k0 : k + e = 0
    · -- then `X` itself is a variation
      have k1 : k ≠ 0 := fun h => e0 (by simpa [h] using k0)
      have vX := ex X hX cX k k1 wX
      have : ∀ m ∈ s, (Var T n).mkQ (Z m) = 0 := by
        refine Sl2.pow_zero' fun z => ?_
        have := (Submodule.Quotient.mk_eq_zero (Var T n)).2 (var_left lr ro (u z) vX)
        rw [eZ] at this
        simpa only [← map_smul, ← map_sum] using this
      exact (Submodule.Quotient.mk_eq_zero _).1 (this 1 h1)
    · exact ex _ (hZ 1) cZ _ k0 wZ
  -- sum over the weights
  obtain ⟨J, X, hX, eX⟩ := Sl2.laurent (left_poly ro) stable hV 1 1
  simp only [one_mul, mul_one] at eX
  have cX : ∀ j ∈ J, T.δb 0 (X j) = 0 := by
    refine Sl2.zpow_zero (s := J) (Y := fun j => T.δb 0 (X j)) fun z => ?_
    have := left_δb lr (Sl2.dg z) V
    rw [c, map_zero, eX, map_sum] at this
    simpa only [map_smul] using this
  have wX : ∀ j ∈ J, Sl2.Wt (left T) j (X j) := by
    intro j hj y
    rw [← sub_eq_zero]
    refine Sl2.zpow_zero (s := J) (Y := fun j => left T (Sl2.dg y) (X j) - ((y ^ j : ℂˣ) : ℂ) • X j) (fun y' => ?_) j hj
    have a : left T (Sl2.dg y) (left T (Sl2.dg y') V) = left T (Sl2.dg (y * y')) V := by
      rw [Sl2.dg_mul, map_mul]; rfl
    rw [eX, eX, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at a
    rw [← a]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_sub, smul_smul, mul_zpow, Units.val_mul, mul_comm ((y ^ j : ℂˣ) : ℂ)]
  have one : V = ∑ j ∈ J, X j := by simpa [Sl2.dg_one] using eX 1
  choose! Y hY dY using fun j (hj : j ∈ J) => key j (X j) (hX j) (cX j hj) (wX j hj)
  obtain ⟨W, hW, eW⟩ : ∑ j ∈ J, Y j ∈ Var T n := sum_mem hY
  refine ⟨W, hW, fun ℓ => ?_⟩
  rw [eW, map_sum]
  have d := HasDerivAt.sum fun j hj => dY j hj ℓ
  convert d using 1
  funext t
  conv_lhs => rw [one]
  simp [left_apply]

variable {P : Programme}

/-- **`InfinitesimalExact` from the core leaf, the finite facts and `SquareNotClosed`.** The other hypotheses stand before it in `Root.lean`. -/
theorem infinitesimalExact (core : ShortDistanceFrame M P) (f : FreeFacts M) (square : SquareNotClosed P)
    (hF : P.FieldOperators) (hL : P.LorentzRestored) (hQ : P.Supercharges) (hM : P.CurrentMultiplet) (hA : P.AnomalyNonzero)
    (la : LabelAlgebra P) : InfinitesimalExact P := by
  intro s e inj _ u hu n V hV c
  obtain ⟨F, h, z, sh⟩ := core s e (hL s e).1
  obtain ⟨-, χ, hd, hs, hh, hn⟩ := spins ⟨F, h⟩ f (hL s e).1
  have lr := la s e
  have wχ (z : ℂˣ) : (P.limit s).T.rot (1, Sl2.dg z) χ = (z : ℂ) ^ 3 • χ := hs.2 _ _ (by simp [Sl2.dg])
  have Ss : (P.limit s).T.LeftScalar 4 ((P.limit s).T.δb 1 χ) := by
    refine ⟨fun A => ?_, weight_iff fun z => ?_⟩
    · rw [lr.rot_δb, hs.1, inv_one]; simp [Fin.sum_univ_two]
    · rw [lr.rot_δb, wχ, inv_dg]
      simp [Fin.sum_univ_two, smul_smul]
      ring_nf
  have Sd := ((hQ s e).1.δ_dim 1 7 χ hd).2
  have Sn := square s e inj lr (hM s e) (hA s e) _ Sd Ss hn
  have ex : ∀ V ∈ (P.limit s).T.dim (n + 1), (P.limit s).T.δb 0 V = 0 → ∀ k : ℤ, k ≠ 0 → Sl2.Wt (left (P.limit s).T) k V → V ∈ Var (P.limit s).T n :=
    fun V hV c k k0 w => exact_of_weight F h z sh f (hF s).1 (hL s e).1 (hQ s e).1 lr Sd Ss Sn hV c k0 w
  rcases hu with rfl | rfl
  · refine infinitesimal (hF s).1 (hL s e).1 lr ex 1 !![0, 1; 0, 0] (fun t => ?_) (e := 2) two_ne_zero (fun z t => ?_) hV c
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.up]
    · simpa using Sl2.dg_up z t
  · refine infinitesimal (hF s).1 (hL s e).1 lr ex 1 !![0, 0; 1, 0] (fun t => ?_) (e := -2) (by norm_num) (fun z t => ?_) hV c
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.lo]
    · have := Sl2.dg_lo z (((z ^ (-2 : ℤ) : ℂˣ) : ℂ) * t)
      rw [← this]
      congr 2
      have z0 : (z : ℂ) ≠ 0 := z.ne_zero
      have e : ((z ^ (-2 : ℤ) : ℂˣ) : ℂ) = ((z : ℂ) ^ 2)⁻¹ := by
        rw [_root_.zpow_neg, Units.val_inv_eq_inv_val]; norm_cast
      rw [e, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 z0), one_mul]

end LatticeDag.RingSplit
