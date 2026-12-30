import Recon.Proof.HeatCalculus

/-! # The node `HeatCommutator`

The translation law of `B`, differentiated at `a = 0`, moves a derivative of the test function to a momentum on one of the two vectors (`step`).
Between heat operators a momentum costs `1/τ`. Induction on the number of derivatives, with `τ = η / (j + 1)`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon.Comm

/-- The test functions with compact support in a slab -/
def slab (r : ℝ) : Set Test := {h | HasCompactSupport h ∧ ∀ x ∈ tsupport h, |x 0| ≤ r}

/-- A unit vector of an axis -/
abbrev ax (μ : Fin 4) : E4 := EuclideanSpace.single μ (1 : ℝ)

theorem slab_deriv {r : ℝ} {h : Test} (hh : h ∈ slab r) (e : E4) : (∂_{e} h : Test) ∈ slab r := by
  have s : tsupport (∂_{e} h : Test) ⊆ tsupport h := by
    refine (closure_mono fun x hx => ?_).trans (tsupport_fderiv_subset ℝ)
    intro h0
    apply hx
    change fderiv ℝ h x e = 0
    rw [h0]; rfl
  exact ⟨hh.1.of_isClosed_subset (isClosed_tsupport _) s, fun x hx => hh.2 x (s hx)⟩

theorem slab_iter {r : ℝ} {h : Test} (hh : h ∈ slab r) {j : ℕ} (i : Fin j → Fin 4) :
    SchwartzMap.iteratedPDeriv ℂ (fun k => EuclideanSpace.single (i k) (1 : ℝ)) h ∈ slab r := by
  induction j with
  | zero => exact hh
  | succ j ih => exact slab_deriv (ih (Fin.tail i)) (ax (i 0))

/-- Multiplication with a cutoff, and `B` after it, is linear on all test functions. -/
theorem cut_linear {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {r : ℝ} (B : Test → H →L[ℂ] H) (A : ℝ) (s : Finset (ℕ × ℕ))
    (b : ∀ h ∈ slab r, ‖B h‖ ≤ A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h)
    (l : ∀ (a : ℂ), ∀ h ∈ slab r, ∀ h' ∈ slab r, B (a • h + h') = a • B h + B h')
    {r' : ℝ} (hr : r' < r) {g : Test} (hg : g ∈ slab r') :
    ∃ (L : Test →ₗ[ℂ] H →L[ℂ] H) (C : ℝ) (S : Finset (ℕ × ℕ)), (∀ f, ‖L f‖ ≤ C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f) ∧
      (∀ e : E4, L (∂_{e} g) = B (∂_{e} g)) ∧
      ∃ δ > 0, ∀ a : E4, ‖a‖ ≤ δ → Deriv.tr a g ∈ slab r ∧ L (Deriv.tr a g) = B (Deriv.tr a g) := by
  obtain ⟨δ, d0, hd⟩ : ∃ δ > 0, r' + δ < r := ⟨(r - r') / 2, by linarith, by linarith⟩
  have K := hg.1.isCompact.cthickening (r := δ)
  have co : Continuous fun p : E4 => |p 0| := by fun_prop
  have KW : Metric.cthickening δ (tsupport g) ⊆ {p : E4 | |p 0| < r} := by
    rw [hg.1.isCompact.cthickening_eq_biUnion_closedBall d0.le]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
    rw [mem_closedBall_iff_norm] at hxy
    have h1 : |x 0 - y 0| ≤ δ := le_trans (by simpa using PiLp.norm_apply_le (x - y) 0) hxy
    have h2 := hg.2 y hy
    have h3 := abs_add_le (x 0 - y 0) (y 0)
    rw [sub_add_cancel] at h3
    change |x 0| < r
    linarith
  obtain ⟨χ, cχ, sχ, oχ, -⟩ := Band.exists_cutoff K (isOpen_lt co continuous_const) KW
  let M : Test →L[ℂ] Test := SchwartzMap.smulLeftCLM ℂ χ
  have hM (f : Test) (x : E4) : M f x = χ x * f x := SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth f x
  have mem (f : Test) : M f ∈ slab r := by
    have s : tsupport (M f) ⊆ tsupport χ := closure_mono fun x hx h0 => hx (by rw [hM, h0, zero_mul])
    exact ⟨cχ.of_isClosed_subset (isClosed_tsupport _) s, fun x hx => (show |x 0| < r from sχ (s hx)).le⟩
  have id (f : Test) (hf : tsupport f ⊆ Metric.cthickening δ (tsupport g)) : M f = f := by
    ext x
    rw [hM]
    by_cases hx : x ∈ tsupport f
    · rw [(eventually_nhdsSet_iff_forall.mp oχ x (hf hx)).self_of_nhds, one_mul]
    · rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]
  have z : B 0 = 0 := by
    have z0 : (0 : Test) ∈ slab r := by simpa using mem 0
    have := l 1 0 z0 0 z0
    simpa using this
  let L : Test →ₗ[ℂ] H →L[ℂ] H :=
    { toFun := fun f => B (M f)
      map_add' := fun f f' => by simpa using l 1 _ (mem f) _ (mem f')
      map_smul' := fun a f => by
        have := l a _ (mem f) _ (mem 0)
        simpa [z] using this }
  have hL (f) : L f = B (M f) := rfl
  have bd : Seminorm.IsBounded (schwartzSeminormFamily ℂ E4 ℂ) (schwartzSeminormFamily ℂ E4 ℂ) M.toLinearMap := fun i => by
    obtain ⟨S, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) ((schwartzSeminormFamily ℂ E4 ℂ i).comp M.toLinearMap)
      (((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i).comp M.continuous)
    exact ⟨S, C, hC⟩
  obtain ⟨C, S, hC⟩ := Seminorm.isBounded_sup bd s
  refine ⟨L, |A| * C, S, fun f => ?_, fun e => ?_, δ, d0, fun a ha => ?_⟩
  · refine (b _ (mem f)).trans ?_
    have := hC f
    calc _ ≤ |A| * s.sup (schwartzSeminormFamily ℂ E4 ℂ) (M f) := by gcongr; exact le_abs_self A
      _ ≤ |A| * (C * S.sup (schwartzSeminormFamily ℂ E4 ℂ) f) := by gcongr; exact this
      _ = _ := by ring
  · rw [hL, id]
    refine Set.Subset.trans ?_ (Metric.self_subset_cthickening _)
    refine (closure_mono fun x hx => ?_).trans (tsupport_fderiv_subset ℝ)
    intro h0
    apply hx
    change fderiv ℝ g x e = 0
    rw [h0]; rfl
  · have s : tsupport (Deriv.tr a g) ⊆ Metric.cthickening δ (tsupport g) := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
      refine Metric.mem_cthickening_of_dist_le x (x - a) δ _ (subset_tsupport _ ?_) (by simpa [dist_eq_norm] using ha)
      simpa using hx
    exact ⟨⟨K.of_isClosed_subset (isClosed_tsupport _) s, fun x hx => (show |x 0| < r from KW (s hx)).le⟩, by rw [hL, id _ s]⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) {κ : ℝ → Test} (L : HeatLaws U κ)

/-- `P_μ e^{-τH} v` -/
def ph (κ : ℝ → Test) (μ : Fin 4) (τ : ℝ) (v : H) : H := (U.P μ ⟨heat U κ τ v, Band.smear_mem_smooth U _ v⟩ : H)

theorem ph_comm (μ : Fin 4) (τ σ : ℝ) (v : H) : ph U κ μ τ (heat U κ σ v) = heat U κ σ (ph U κ μ τ v) := by
  have := congrArg Subtype.val (Energy.P_act U μ (κ σ) ⟨heat U κ τ v, Band.smear_mem_smooth U _ v⟩)
  refine Eq.trans ?_ this
  exact congrArg (fun w : U.smooth => (U.P μ w : H)) (Subtype.ext (Band.smear_comm U _ _ v))

include L in
/-- The derivative of the two vectors of the translation law along an axis -/
theorem path (μ : Fin 4) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v,
    HasDerivAt (fun r : ℝ => heat U κ (τ + s * (r • ax μ) 0) (U.trans (-space (r • ax μ)) v)) (c • ph U κ μ τ v) 0 := by
  by_cases h : μ = 0
  · subst h
    refine ⟨-s, by rcases hs with rfl | rfl <;> simp, fun v => ?_⟩
    have e (r : ℝ) : -space (r • ax 0) = 0 := by simp [space, e0]
    have i : HasDerivAt (fun r : ℝ => τ + s * r) s 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add τ
    have d := (L.deriv τ hτ v).scomp_of_eq (0 : ℝ) i (by simp)
    simp only [e, Move.trans_zero]
    convert d using 1
    · ext r; simp
    · rw [smul_neg, neg_smul, Complex.coe_smul]; rfl
  · refine ⟨I, by simp, fun v => ?_⟩
    have h' : (0 : Fin 4) ≠ μ := Ne.symm h
    have e1 (r : ℝ) : (r • ax μ) 0 = 0 := by simp [h, h']
    have e2 (r : ℝ) : -space (r • ax μ) = (-r) • ax μ := by rw [space, e1]; simp
    simp only [e1, e2, mul_zero, add_zero, L.trans]
    have a : HasDerivAt (fun r : ℝ => (-r) • ax μ) (-ax μ) 0 := by simpa using (hasDerivAt_neg (0 : ℝ)).smul_const (ax μ)
    have g := Energy.gen_hasFDerivAt U ⟨heat U κ τ v, Band.smear_mem_smooth U _ v⟩
    have d := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) g a (by simp)
    convert d using 1
    rw [map_neg]
    change I • ((if μ = 0 then -I else I) • (U.gen (ax μ) ⟨heat U κ τ v, Band.smear_mem_smooth U _ v⟩ : H)) = _
    rw [if_neg h, smul_smul, I_mul_I, neg_one_smul]; rfl

include L in
/-- One derivative of the test function -/
theorem step {η : ℝ} (hη : 0 < η) (B : Test → H →L[ℂ] H) (A : ℝ) (s : Finset (ℕ × ℕ))
    (b : ∀ h ∈ slab (η / 2), ‖B h‖ ≤ A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h)
    (l : ∀ (a : ℂ), ∀ h ∈ slab (η / 2), ∀ h' ∈ slab (η / 2), B (a • h + h') = a • B h + B h')
    (t : ∀ σ > 0, ∀ a : E4, |a 0| < σ → ∀ h ∈ slab (η / 2), ∀ h' ∈ slab (η / 2), (∀ x, h' (x + a) = h x) → ∀ u v,
        ⟪heat U κ (σ + a 0) (U.trans (-space a) u), B h (heat U κ (σ - a 0) (U.trans (-space a) v))⟫_ℂ = ⟪heat U κ σ u, B h' (heat U κ σ v)⟫_ℂ)
    {g : Test} (hg : g ∈ slab (η / 4)) (μ : Fin 4) {τ : ℝ} (hτ : 0 < τ) : ∃ c c' : ℂ, ‖c‖ = 1 ∧ ‖c'‖ = 1 ∧ ∀ u v,
      ⟪heat U κ τ u, B (∂_{ax μ} g) (heat U κ τ v)⟫_ℂ =
        c * ⟪ph U κ μ τ u, B g (heat U κ τ v)⟫_ℂ + c' * ⟪heat U κ τ u, B g (ph U κ μ τ v)⟫_ℂ := by
  obtain ⟨c, hc, dc⟩ := path U L μ hτ 1 (Or.inl rfl)
  obtain ⟨c', hc', dc'⟩ := path U L μ hτ (-1) (Or.inr rfl)
  refine ⟨-(starRingEnd ℂ) c, -c', by simpa using hc, by simpa using hc', fun u v => ?_⟩
  obtain ⟨E, C, S, hE, hd, δ, d0, near⟩ := cut_linear B A s b l (show η / 4 < η / 2 by linarith) hg
  have g2 : g ∈ slab (η / 2) := ⟨hg.1, fun x hx => (hg.2 x hx).trans (by linarith)⟩
  have dE := Deriv.hasDerivAt_tr E S C hE g (ax μ)
  have dR := (hasDerivAt_const (0 : ℝ) (heat U κ τ u)).inner ℂ
    ((((ContinuousLinearMap.apply ℂ H (heat U κ τ v)).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) dE)
  have dL := (dc u).inner ℂ ((((B g).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (dc' v))
  have ev : (fun r : ℝ => ⟪heat U κ (τ + 1 * (r • ax μ) 0) (U.trans (-space (r • ax μ)) u),
      B g (heat U κ (τ + -1 * (r • ax μ) 0) (U.trans (-space (r • ax μ)) v))⟫_ℂ) =ᶠ[𝓝 0]
      fun r : ℝ => ⟪heat U κ τ u, E (Deriv.tr (r • ax μ) g) (heat U κ τ v)⟫_ℂ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min d0 hτ)] with r hr
    rw [mem_ball_zero_iff] at hr
    have n : ‖r • ax μ‖ = ‖r‖ := by simp [norm_smul]
    have n0 : |(r • ax μ) 0| ≤ ‖r‖ := by rw [← n]; simpa using PiLp.norm_apply_le (r • ax μ) 0
    obtain ⟨m, q⟩ := near (r • ax μ) (n.trans_le (hr.le.trans (min_le_left _ _)))
    rw [q, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact t τ hτ (r • ax μ) (n0.trans_lt (hr.trans_le (min_le_right _ _))) g g2 _ m (fun x => by simp) u v
  have k := (dR.congr_of_eventuallyEq ev).unique dL
  have z1 : -space ((0 : ℝ) • ax μ) = 0 := by simp [space]
  have z2 : ((0 : ℝ) • ax μ) 0 = 0 := by simp
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply, ContinuousLinearMap.neg_apply,
    inner_zero_left, add_zero, inner_neg_right, hd, z1, z2, Move.trans_zero, mul_zero, map_smul, inner_smul_left, inner_smul_right] at k
  linear_combination -k

/-- **The node `HeatCommutator`.** -/
theorem _root_.Recon.heatCommutator : HeatCommutator := by
  intro j
  refine ⟨(2 * (j + 1)) ^ j, fun H _ _ _ U sp κ hκ η hη B A s => ?_⟩
  intro D b l t i h hc hs u v
  have L := heatCalculus H U sp κ hκ
  have key : ∀ (j : ℕ) (i : Fin j → Fin 4) (τ : ℝ), 0 < τ → ∀ u v : H,
      ‖⟪heat U κ ((j + 1) * τ) u, B (SchwartzMap.iteratedPDeriv ℂ (fun k => EuclideanSpace.single (i k) (1 : ℝ)) h) (heat U κ ((j + 1) * τ) v)⟫_ℂ‖ ≤
        (2 / τ) ^ j * (A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h) * ‖u‖ * ‖v‖ := by
    intro j
    induction j with
    | zero =>
      intro i τ hτ u v
      have m : h ∈ slab (η / 2) := ⟨hc, fun x hx => (hs x hx).trans (by linarith)⟩
      have b0 := b h m
      simp only [CharP.cast_eq_zero, zero_add, one_mul, pow_zero, SchwartzMap.iteratedPDeriv_zero]
      calc _ ≤ ‖heat U κ τ u‖ * (‖B h‖ * ‖heat U κ τ v‖) := (norm_inner_le_norm _ _).trans (by gcongr; exact (B h).le_opNorm _)
        _ ≤ ‖u‖ * (A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖v‖) := by
            have := (norm_nonneg _).trans b0
            gcongr
            · exact L.norm τ hτ u
            · exact L.norm τ hτ v
        _ = _ := by ring
    | succ j ih =>
      intro i τ hτ u v
      obtain ⟨c, c', nc, nc', e⟩ := step U L hη B A s b l t (slab_iter (r := η / 4) ⟨hc, hs⟩ (Fin.tail i)) (i 0) hτ
      have sp (w : H) : heat U κ (((j + 1 : ℕ) + 1) * τ) w = heat U κ τ (heat U κ ((j + 1) * τ) w) := by
        rw [L.add τ hτ _ (by positivity)]; congr 2; push_cast; ring
      have sw (w : H) : heat U κ τ (heat U κ ((j + 1) * τ) w) = heat U κ ((j + 1) * τ) (heat U κ τ w) := Band.smear_comm U _ _ w
      rw [sp, sp]
      refine (congrArg norm (e _ _)).trans_le ?_
      rw [ph_comm, ph_comm, sw, sw]
      have a1 := ih (Fin.tail i) τ hτ (ph U κ (i 0) τ u) (heat U κ τ v)
      have a2 := ih (Fin.tail i) τ hτ (heat U κ τ u) (ph U κ (i 0) τ v)
      have p (w : H) : ‖ph U κ (i 0) τ w‖ ≤ ‖w‖ / τ := L.momentum τ hτ (i 0) w
      have m : h ∈ slab (η / 2) := ⟨hc, fun x hx => (hs x hx).trans (by linarith)⟩
      have q := (norm_nonneg _).trans (b h m)
      set Q := A * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, nc, nc', one_mul, one_mul]
      calc _ ≤ (2 / τ) ^ j * Q * (‖u‖ / τ) * ‖v‖ + (2 / τ) ^ j * Q * ‖u‖ * (‖v‖ / τ) := by
            refine add_le_add (a1.trans ?_) (a2.trans ?_)
            · gcongr
              · exact p u
              · exact L.norm τ hτ v
            · gcongr
              · exact L.norm τ hτ u
              · exact p v
        _ = _ := by rw [pow_succ]; ring
  have k := key j i (η / (j + 1)) (by positivity) u v
  have n : (j + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ n] at k
  refine k.trans (le_of_eq ?_)
  rw [show 2 / (η / ((j : ℝ) + 1)) = 2 * (j + 1) / η by field_simp, div_pow]; ring

example : HeatCommutator := heatCommutator

end Recon.Comm
