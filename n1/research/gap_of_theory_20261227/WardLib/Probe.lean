import WardDag.ScalarPart
import GoT.Stmt.StaticField
import GoT.Stmt.VacuumValue
import GoT.Stmt.RotationCovariance
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
namespace GoT
namespace WardProof.Probe
variable {T : Theory}

/-- Shrinking densities exist at every point. -/
theorem shr (x : E4) : ∃ e : ℕ → Test, ShrinksTo x e := by
  have key (n : ℕ) : ∃ f : Test, (∀ y, 0 ≤ (f y).re ∧ (f y).im = 0) ∧ ∫ y, f y = 1 ∧
      tsupport f ⊆ Metric.closedBall x (1 / (n + 1)) := by
    let b : ContDiffBump x := ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
      apply one_div_lt_one_div_of_lt <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
    let g : E4 → ℂ := fun y => ((b.normed volume y : ℝ) : ℂ)
    have gs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
    have ts : tsupport g ⊆ Metric.closedBall x (1 / (n + 1)) := by
      rw [← b.tsupport_normed_eq (μ := volume)]
      exact closure_mono fun y hy h => hy (by simp [g, h])
    have gc : HasCompactSupport g :=
      (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) ts
    let f : Test :=
      { toFun := g
        smooth' := gs
        decay' := fun k n => by
          have c : Continuous fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ :=
            (continuous_norm.pow k).mul (gs.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).norm
          obtain ⟨x₀, hx₀⟩ := c.exists_forall_ge_of_hasCompactSupport
            ((gc.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left)
          exact ⟨_, hx₀⟩ }
    refine ⟨f, fun y => ⟨b.nonneg_normed y, rfl⟩, ?_, ts⟩
    change ∫ y, ((b.normed volume y : ℝ) : ℂ) = 1
    rw [integral_complex_ofReal, b.integral_normed]; rfl
  choose f hf using key
  exact ⟨f, hf⟩

theorem omega_ne (h : Core T) : (T.Ω : T.H) ≠ 0 := fun e => by
  have := h.vacuum_norm; rw [e, norm_zero] at this; exact zero_ne_one this

theorem condensate_unique {v v' : ℂ} (a : T.Condensate v) (b : T.Condensate v') : v = v' := by
  obtain ⟨f, hf⟩ := shr (0 : E4)
  have := (a (f 0)).symm.trans (b (f 0)); simpa [(hf 0).2.1] using this

/-- A probe is a functional blind to numbers plus a multiple of "constant + vacuum value". -/
theorem probe_split (SF : Stmt.StaticField) (h : Core T) {vev : T.L →ₗ[ℂ] ℂ}
    (hv : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x) (P : T.Probe) :
    ∃ ℓ : T.L →ₗ[ℂ] ℂ, (∀ V, T.Static V → ℓ V = 0) ∧ ∀ z V, P.on z V = P.lam * (z + vev V) + ℓ V := by
  refine ⟨P.ev - P.lam • vev, fun V hV => ?_, fun z V => by simp [Theory.Probe.on]; ring⟩
  obtain ⟨c, hc⟩ := SF T h V hV
  obtain ⟨f, hf⟩ := shr (0 : E4)
  have k := hv V (f 0)
  rw [hc, (hf 0).2.1] at k
  have e : vev V = c := by
    simp only [mul_one, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_smul, inner_smul_right] at k
    rw [inner_self_eq_norm_sq_to_K, h.vacuum_norm] at k; simpa using k.symm
  simp [P.unit V c hc, e]

/-- Rotating a probe gives a probe, so the bound can be moved to a direction of time zero. -/
theorem probe_rot (SF : Stmt.StaticField) (VV : Stmt.VacuumValue) (RC : Stmt.RotationCovariance) (h : Core T)
    (P : T.Probe) (g : SL2 × SL2) (V : T.L) (hV : T.Static V) :
    P.ev (T.rot g V) = P.ev V := by
  obtain ⟨vev, hv, -, -, rt, -⟩ := VV T h
  obtain ⟨ℓ, l0, hl⟩ := probe_split SF h hv P
  have dd0 (α α') : T.dd α α' V = 0 := by simp [Theory.dd, hV _]
  have st : T.Static (T.rot g V) := by
    have z (β β') : T.dd β β' (T.rot g V) = 0 := by
      have k (α α') := ((RC T h g.1 g.2 V).1 α α').symm
      simp only [dd0, map_zero, Fin.sum_univ_two] at k
      have a := g.1.det_coe; have b := g.2.det_coe
      rw [det_fin_two] at a b
      simp only [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two] at k
      have k00 := k 0 0; have k01 := k 0 1; have k10 := k 1 0; have k11 := k 1 1
      simp at k00 k01 k10 k11
      set A := g.1.1; set B := g.2.1
      have R (i j : Fin 2) : T.dd i j (T.rot g V) = ((A 0 0 * A 1 1 - A 0 1 * A 1 0) *
        (B 0 0 * B 1 1 - B 0 1 * B 1 0)) • T.dd i j (T.rot g V) := by rw [a, b]; simp
      have sol : ∀ i j : Fin 2, T.dd i j (T.rot g V) = 0 := by
        refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rw [R]
        · linear_combination (norm := module) (A 0 0 * B 0 0) • k00 + (A 0 0 * B 0 1) • k01 + (A 0 1 * B 0 0) • k10 + (A 0 1 * B 0 1) • k11
        · linear_combination (norm := module) (A 0 0 * B 1 0) • k00 + (A 0 0 * B 1 1) • k01 + (A 0 1 * B 1 0) • k10 + (A 0 1 * B 1 1) • k11
        · linear_combination (norm := module) (A 1 0 * B 0 0) • k00 + (A 1 0 * B 0 1) • k01 + (A 1 1 * B 0 0) • k10 + (A 1 1 * B 0 1) • k11
        · linear_combination (norm := module) (A 1 0 * B 1 0) • k00 + (A 1 0 * B 1 1) • k01 + (A 1 1 * B 1 0) • k10 + (A 1 1 * B 1 1) • k11
      exact sol β β'
    intro μ
    have z00 := z 0 0; have z01 := z 0 1; have z10 := z 1 0; have z11 := z 1 1
    simp [Theory.dd, tm, pauli, Fin.sum_univ_four] at z00 z01 z10 z11
    have t (X : T.L) (e : I • X = 0) : X = 0 := (smul_eq_zero.mp e).resolve_left I_ne_zero
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (norm := module) (1/2 : ℂ) • z00 + (1/2 : ℂ) • z11
    · exact t _ (by linear_combination (norm := module) (-1/2 : ℂ) • z01 + (-1/2 : ℂ) • z10)
    · linear_combination (norm := module) (1/2 : ℂ) • z10 - (1/2 : ℂ) • z01
    · exact t _ (by linear_combination (norm := module) (1/2 : ℂ) • z11 - (1/2 : ℂ) • z00)
  have e₁ := hl 0 V; have e₂ := hl 0 (T.rot g V)
  simp only [Theory.Probe.on, l0 _ hV, l0 _ st, rt, mul_zero, zero_add, add_zero] at e₁ e₂
  rw [e₁, e₂]

/-- N8, last clause holds for every mean, given the constancy of the coefficients. -/
theorem mean_unique {n m : ℕ} {S : T.ShortDistance n m} {c c' M M'} (a : S.IsMean c M) (b : S.IsMean c' M')
    {s} (s0 : 0 < s) (s1 : s ≤ S.r₀ (1 / 2)) {V W} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    c s V W = c' s V W ∧ M s V W = M' s V W := by
  refine ⟨(a.mean_c s s0 s1 V hV W hW).trans (b.mean_c s s0 s1 V hV W hW).symm, ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, a.mean s s0 s1 V hV W hW ℓ, b.mean s s0 s1 V hV W hW ℓ, sub_self]

/-- What N9 needs from it. -/
theorem scalar_nonscalar (SP : Ward.ScalarPart) (h : Core T) {V : T.L} (hV : V ∈ T.nonscalar)
    (i : ∀ g, T.rot g V = V) : V = 0 := by
  obtain ⟨⟨p, a, -, c, -⟩, -⟩ := SP T h
  rw [← c V i]
  refine Submodule.span_induction (p := fun V _ => p V = 0) ?_ (map_zero _) ?_ ?_ hV
  · rintro _ ⟨g, W, rfl⟩; rw [map_sub, a, sub_self]
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro t x _ hx; rw [map_smul, hx, smul_zero]
end WardProof.Probe
end GoT
