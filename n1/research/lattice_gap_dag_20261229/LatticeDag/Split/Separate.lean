import LatticeDag.Split.WardHalf

/-!
# Two-point functions determine a label

`pair_separates`: a label whose two-point functions with every other label vanish is zero. This is the theorem of Reeh and Schlieder for the labels, proved from the Euclidean functions:

* if the two-point functions of `V` vanish, `V` gives zero as the first field in time (positivity: `φ_{V*}(h) Ω = 0`);
* the functions are covariant under rotations, so `V` gives zero whenever its point is the lowest in the direction 1;
* these points are an open set among the points in the order of time, and the functions are analytic there. So `V` gives zero at every place.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace Matrix
open MeasureTheory Filter Set Complex GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Action LatticeDag.Symmetry

namespace LatticeDag.Split

/-- A function that is holomorphic in the tube and zero on an open set of Euclidean points in the order of time is zero at all of them. -/
theorem zero_of_open {k : ℕ} {F : (Fin k → Fin 4 → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (tube k)) {O : Set (Fin k → E4)} (hO : IsOpen O) {x₀ : Fin k → E4}
    (m : x₀ ∈ O) (o₀ : ∀ i j, i < j → x₀ i 0 < x₀ j 0) (z : ∀ x ∈ O, F (euclid x) = 0) {x : Fin k → E4} (hx : ∀ i j, i < j → x i 0 < x j 0) :
    F (euclid x) = 0 := by
  let l : ℂ → Fin k → Fin 4 → ℂ := fun w => euclid x₀ + w • (euclid x - euclid x₀)
  let y : ℝ → Fin k → E4 := fun r => x₀ + r • (x - x₀)
  have ly (r : ℝ) : l r = euclid (y r) := by
    funext j μ
    simp only [l, y, euclid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    split_ifs <;> push_cast <;> ring
  have l0 : l 0 = euclid x₀ := by simp [l]
  have l1 : l 1 = euclid x := by simp [l]
  have ld : Differentiable ℂ l := (differentiable_const _).add (differentiable_id.smul_const _)
  have Uo : IsOpen (l ⁻¹' tube k) := tube_open.preimage ld.continuous
  have Uc : Convex ℝ (l ⁻¹' tube k) := by
    intro p hp q hq a b ha hb hab
    have e : l (a • p + b • q) = a • l p + b • l q := by
      have : euclid x₀ = a • euclid x₀ + b • euclid x₀ := by rw [← add_smul, hab, one_smul]
      funext j μ
      have := congrFun (congrFun this j) μ
      simp only [l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at this ⊢
      linear_combination this
    change l _ ∈ tube k
    rw [e]
    exact tube_convex hp hq ha hb hab
  have m0 : (0 : ℂ) ∈ l ⁻¹' tube k := by change l 0 ∈ tube k; rw [l0]; exact euclid_mem o₀
  have m1 : (1 : ℂ) ∈ l ⁻¹' tube k := by change l 1 ∈ tube k; rw [l1]; exact euclid_mem hx
  have an : DifferentiableOn ℂ (F ∘ l) (l ⁻¹' tube k) := hF.comp ld.differentiableOn fun w hw => hw
  have r0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp r0, Eventually.of_forall fun n h => ?_⟩
    have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact k.ne' (Complex.ofReal_eq_zero.mp h)
  have yc : Continuous y := by fun_prop
  have ev : ∀ᶠ r in 𝓝 (0 : ℝ), y r ∈ O := yc.continuousAt.eventually_mem (hO.mem_nhds (by simpa [y] using m))
  have := (an.analyticOnNhd Uo).eqOn_zero_of_preconnected_of_frequently_eq_zero Uc.isPreconnected m0
    (t.frequently ((r0.eventually ev).mono fun n h => by rw [comp_apply, ly]; exact z _ h).frequently) m1
  simpa [l1] using this

/-- The quarter turn from the direction 1 to the time direction. -/
theorem quarter : ∃ A C : SL2, A.1 ∈ unitary M2 ∧ C.1 ∈ unitary M2 ∧ ∃ R : E4 → E4, Injective R ∧ (∀ x, euc (R x) = A.1 * euc x * C.1ᵀ) ∧ ∀ x, R x 0 = x 1 := by
  let e (μ : Fin 4) : E4 := EuclideanSpace.single μ 1
  obtain ⟨g, g1, g2, hg⟩ := WardProof.MeanCoefficient.turn (e 1) (e 0) (by simp [e]) (by simp [e])
  obtain ⟨R, hR⟩ := WardProof.Turn.isom g g1 g2
  refine ⟨g.1, g.2, g1, g2, R, R.injective, hR, fun x => ?_⟩
  have k : R (e 1) = e 0 := NeutralExp.euc_inj ((hR _).trans hg.symm)
  have h := R.inner_map_map (e 1) x
  rw [k] at h
  simpa [e, EuclideanSpace.inner_single_left] using h

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem update_head2 {α : Type*} (a b c : α) : update ![a, b] 0 c = ![c, b] := by funext j; fin_cases j <;> rfl

/-- The labels whose two-point functions vanish. -/
def pairNull (G : Points) : Submodule ℂ Label where
  carrier := {V | ∀ (W : Label) (x : Fin 2 → E4), Injective x → G 2 x ![V, W] = 0}
  zero_mem' := fun W x _ => (G 2 x).map_coord_zero (i := 0) rfl
  add_mem' := fun {V V'} h h' W x hx => by
    have := (G 2 x).map_update_add ![V, W] 0 V V'
    simp only [update_head2] at this
    exact this.trans (by rw [h W x hx, h' W x hx, add_zero])
  smul_mem' := fun c V h W x hx => by
    have := (G 2 x).map_update_smul ![V, W] 0 c V
    simp only [update_head2] at this
    exact this.trans (by rw [h W x hx, smul_zero])

theorem neg_one_unitary : (-1 : SL2).1 ∈ unitary M2 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, unitary.mem_iff]; simp

theorem rot_rot (g g' : SL2 × SL2) (V : Label) : o.rot g (o.rot g' V) = o.rot (g * g') V := by rw [map_mul]; rfl

theorem pairNull_rot (rot : RotationClauses G o) (A C : SL2) (hA : A.1 ∈ unitary M2) (hC : C.1 ∈ unitary M2) {V : Label} (hV : V ∈ pairNull G) :
    o.rot (A, C) V ∈ pairNull G := by
  intro W x' hx'
  obtain ⟨R, hR⟩ := WardProof.Turn.isom (A, C) hA hC
  have e := rot.covariant 2 A C hA hC (fun j => R.symm (x' j)) x' (R.symm.injective.comp hx') (fun j => by rw [← hR, R.apply_symm_apply]) ![V, o.rot (A, C)⁻¹ W]
  have e' : (fun j => o.rot (A, C) (![V, o.rot (A, C)⁻¹ W] j)) = ![o.rot (A, C) V, W] := by
    funext j; fin_cases j
    · rfl
    · change o.rot (A, C) (o.rot (A, C)⁻¹ W) = W
      rw [rot_rot, mul_inv_cancel, map_one]; rfl
  rw [e'] at e
  rw [e]
  exact hV _ _ (R.symm.injective.comp hx')

/-- A field with vanishing two-point functions gives zero as the first field. -/
theorem first_zero (B : Built S G o M) {V : Label} (hV : V ∈ pairNull G) (h : Test) (hh : HasCompactSupport h) (v : M.T.U.smooth) :
    ⟪(M.T.Ω : M.T.H), (M.T.field (M.read V) h v : M.T.H)⟫_ℂ = 0 := by
  have st := B.fields.field_star (M.read V) h (FieldNodes.cj h) (FieldNodes.cj_apply h)
  have ch : HasCompactSupport (FieldNodes.cj h) := hh.comp_left (g := conj) (map_zero _)
  let u : M.T.U.smooth := M.T.field (M.T.star (M.read V)) (FieldNodes.cj h) M.T.Ω
  have e : ⟪(M.T.Ω : M.T.H), (M.T.field (M.read V) h u : M.T.H)⟫_ℂ = 0 := by
    have c0 : Continues M.T (fun _ : Fin 2 => (0 : M.T.L)) fun _ => 0 := ⟨differentiableOn_const _, fun f _ => by simp⟩
    have := RingSplit.vev_eq (B.continues 2 ![V, o.star V]) c0 (fun x hx => by
      rw [B.value 2 _ x hx]
      exact hV _ x fun a b e => by
        rcases lt_trichotomy a b with n | n | n
        · exact absurd (hx _ _ n) (by rw [e]; exact lt_irrefl _)
        · exact n
        · exact absurd (hx _ _ n) (by rw [e]; exact lt_irrefl _)) ![h, FieldNodes.cj h] (fun j => by fin_cases j; exacts [hh, ch])
    simpa [vev, List.ofFn_succ, u, B.star] using this
  rw [st] at e ⊢
  have u0 : u = 0 := Subtype.ext (inner_self_eq_zero.1 e)
  change ⟪(u : M.T.H), (v : M.T.H)⟫_ℂ = 0
  rw [u0]; simp

/-- The point of such a field is the first in time. -/
theorem first_point (B : Built S G o M) {k : ℕ} (V : Fin (k + 1) → Label) (hV : V 0 ∈ pairNull G) (x : Fin (k + 1) → E4) (hx : ∀ i j, i < j → x i 0 < x j 0) :
    G (k + 1) x V = 0 := by
  rw [← B.value _ V x hx]
  have c0 : Continues M.T (fun j => M.read (V j)) fun _ => 0 := by
    refine ⟨differentiableOn_const _, fun f hf => ?_⟩
    have := first_zero B hV (f 0) (hf 0) ((List.ofFn fun j : Fin k => M.T.field (M.read (V j.succ)) (f j.succ)).prod M.T.Ω)
    simp only [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    rw [this]; simp
  exact continues_unique_euclid (B.continues _ V) c0 hx

theorem hom_rot (g : SL2 × SL2) {V : Label} (h : Hom o V) : Hom o (o.rot g V) := by
  have c : o.par (o.rot g V) = o.rot g (o.par V) := by
    rw [Ops.par, rot_rot, rot_rot, show ((-1, -1) : SL2 × SL2) * g = g * (-1, -1) from by ext <;> simp]
  rcases h with h | h
  · left; rw [c, h]
  · right; rw [c, h, map_neg]

/-- The point of such a field is the lowest in the direction 1. -/
theorem lowest_point (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) {k : ℕ} (i : Fin k) (V : Fin k → Label) (hV : V i ∈ pairNull G)
    (hom : ∀ a, Hom o (V a)) (x : Fin k → E4) (hx : Injective fun a => x a 1) (low : ∀ a, a ≠ i → x i 1 < x a 1) : G k x V = 0 := by
  obtain ⟨A, C, hA, hC, R, Ri, hR, R0⟩ := quarter
  rcases k with _ | k
  · exact i.elim0
  have ix : Injective x := fun a b e => hx (by simp only [e])
  rw [← rot.covariant (k + 1) A C hA hC x (fun j => R (x j)) ix (fun j => hR _) V]
  let t : Fin (k + 1) → ℝ := fun a => R (x a) 0
  have ti : Injective t := fun a b e => hx (by simpa [t, R0] using e)
  let σ := Tuple.sort t
  have mono : StrictMono (t ∘ σ) := (Tuple.monotone_sort t).strictMono_of_injective (ti.comp σ.injective)
  have s0 : σ 0 = i := by
    by_contra n
    have h1 : t i < t (σ 0) := by simpa [t, R0] using low _ n
    have h2 := mono.monotone (Fin.zero_le (σ.symm i))
    simp only [comp_apply, Equiv.apply_symm_apply] at h2
    exact absurd h1 (not_lt.2 h2)
  refine (perm_zero pt σ (fun a => hom_rot _ (hom a)) (Ri.comp ix)).mp ?_
  exact first_point B _ (by rw [comp_apply, s0]; exact pairNull_rot rot A C hA hC hV) _ fun a b l => mono l

/-- Points in the order of time, homogeneous labels. -/
theorem ordered_zero (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) {k : ℕ} (i : Fin k) (V : Fin k → Label) (hV : V i ∈ pairNull G)
    (hom : ∀ a, Hom o (V a)) (x : Fin k → E4) (hx : ∀ a b, a < b → x a 0 < x b 0) : G k x V = 0 := by
  rw [← B.value _ V x hx]
  have c (a : Fin k) (μ : Fin 4) : Continuous fun x : Fin k → E4 => x a μ := (EuclideanSpace.proj μ : E4 →L[ℝ] ℝ).continuous.comp (continuous_apply a)
  let O : Set (Fin k → E4) := (⋂ a, ⋂ b, {x | a < b → x a 0 < x b 0}) ∩ ((⋂ a, ⋂ b, {x | a ≠ b → x a 1 ≠ x b 1}) ∩ ⋂ a, {x | a ≠ i → x i 1 < x a 1})
  have hO : IsOpen O := by
    refine IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
      (IsOpen.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_) (isOpen_iInter_of_finite fun a => ?_))
    · by_cases h : a < b
      · simpa [h] using isOpen_lt (c a 0) (c b 0)
      · simp [h]
    · by_cases h : a = b
      · simp [h]
      · simpa [h] using isOpen_ne_fun (c a 1) (c b 1)
    · by_cases h : a = i
      · simp [h]
      · simpa [h] using isOpen_lt (c i 1) (c a 1)
  let x₀ : Fin k → E4 := fun a => (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a.val, if a = i then -1 else a.val, 0, 0]
  have t0 (a) : x₀ a 0 = a.val := rfl
  have t1 (a) : x₀ a 1 = if a = i then -1 else (a.val : ℝ) := rfl
  have o0 (a b : Fin k) (h : a < b) : x₀ a 0 < x₀ b 0 := by rw [t0, t0]; exact Nat.cast_lt.2 h
  have m : x₀ ∈ O := by
    refine ⟨mem_iInter.2 fun a => mem_iInter.2 fun b => o0 a b, mem_iInter.2 fun a => mem_iInter.2 fun b => fun n => ?_, mem_iInter.2 fun a => fun n => ?_⟩
    · rw [t1, t1]
      have pa : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      have pb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      split_ifs with h h' h'
      · exact absurd (h.trans h'.symm) n
      · linarith
      · linarith
      · exact fun e => n (Fin.ext (Nat.cast_injective e))
    · rw [t1, t1, if_pos rfl, if_neg n]
      have pa : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      linarith
  refine zero_of_open (B.continues k V).1 hO m o0 (fun y hy => ?_) hx
  obtain ⟨h1, h2, h3⟩ := hy
  simp only [mem_iInter, mem_setOf_eq] at h1 h2 h3
  rw [B.value k V y h1]
  exact lowest_point pt rot B i V hV hom y (fun a b e => by_contra fun n => h2 a b n e) h3

/-- **Two-point functions determine a label.** -/
theorem pairNull_le (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) : pairNull G ≤ null G := by
  have hp (V) (hV : V ∈ pairNull G) : o.par V ∈ pairNull G := pairNull_rot rot (-1) (-1) neg_one_unitary neg_one_unitary hV
  have pp (V) : o.par (o.par V) = V := opar_opar V
  refine null_of_ordered pt _ hp fun k i V x hV hx => ?_
  have s2 (s : Finset (Fin k)) : ∀ V : Fin k → Label, V i ∈ pairNull G → (∀ a ∉ s, Hom o (V a)) → G k x V = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun V hV hom => ordered_zero pt rot B i V hV (fun a => hom a (Finset.not_mem_empty a)) x hx
    | insert a s _ ih =>
      intro V hV hom
      have part (W : Label) (hW : Hom o W) (hi : a = i → W ∈ pairNull G) : G k x (update V a W) = 0 := by
        refine ih _ ?_ fun b hb => ?_
        · by_cases e : i = a
          · subst e; rw [update_self]; exact hi rfl
          · rw [update_of_ne e]; exact hV
        · by_cases e : b = a
          · subst e; rw [update_self]; exact hW
          · rw [update_of_ne e]; exact hom b fun m => (Finset.mem_insert.mp m).elim e hb
      have split : V = update V a ((1 / 2 : ℂ) • (V a + o.par (V a)) + (1 / 2 : ℂ) • (V a - o.par (V a))) := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
        norm_num
      rw [split, (G k x).map_update_add, part, part, add_zero]
      · right; rw [map_smul, map_sub, pp, ← smul_neg, neg_sub]
      · rintro rfl; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hV (hp _ hV))
      · left; rw [map_smul, map_add, pp, add_comm]
      · rintro rfl; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hV (hp _ hV))
  exact s2 Finset.univ V hV fun a ha => absurd (Finset.mem_univ a) ha

/-- The same for the functional `ω` on words. -/
theorem pair_separates (pt : PointClauses S G o) (rot : RotationClauses G o) (B : Built S G o M) {ω : Word M.T.L → ℂ} (r : LatticeDag.Xi.Rep (kernelOf G M B.onto) ω) {V : M.T.L}
    (z : ∀ (W : M.T.L) (g h : Test), SepA [g, h] → ω [(V, g), (W, h)] = 0) : V = 0 := by
  obtain ⟨V, rfl⟩ := B.onto V
  have : V ∈ pairNull G := fun W x hx => by
    refine RingSplit.zero_of_smeared (g := fun x => G 2 x ![V, W]) ((pt.smooth 2 _).continuousOn) (fun f hf => ?_) hx
    have e := r 2 (fun j => (M.read (![V, W] j), f j)) hf
    have l : (List.ofFn fun j : Fin 2 => (M.read (![V, W] j), f j)) = [(M.read V, f 0), (M.read W, f 1)] := by simp [List.ofFn_succ]
    rw [l, z _ _ _ (by simpa [tests, List.ofFn_succ] using (sepA_tests fun j : Fin 2 => (M.read (![V, W] j), f j)).2 hf)] at e
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : Injective x
    · rw [kernel_read B hx]
    · have := prod_noninj hf hx
      simp only [this, mul_zero]
  have := (null_iff B V 0).1 (by simpa using pairNull_le pt rot B this)
  simpa using this

end LatticeDag.Split
