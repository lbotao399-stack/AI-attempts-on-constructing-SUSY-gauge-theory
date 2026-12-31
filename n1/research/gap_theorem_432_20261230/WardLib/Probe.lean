import GoT.Stmt.StaticField
import WardDag.ScalarPart
import WardDag.Terms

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
