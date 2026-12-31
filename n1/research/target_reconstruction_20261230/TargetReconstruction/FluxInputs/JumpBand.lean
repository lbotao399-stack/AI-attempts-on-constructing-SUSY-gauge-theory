import TargetReconstruction.FluxInputs.JumpIntegral
import TargetReconstruction.FluxInputs.JumpWeights
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

structure Data (o : Ops V) (G : Points V) (T : Theory V) (J : Fin 4 → V)
    (D : V →ₗ[ℂ] V) (b : X → ℝ) (τ ρ r : ℝ) : Prop where
  exchange : ExchangeNode
  E : Euclidean o G
  W : Wightman o T
  R : Regular T
  C : Continues T G
  odd : ∀ μ, o.par (J μ) = -J μ
  bump : Bump o G J D
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  unit : ∀ ξ, ∑ j, ξ j ^ 2 ≤ r ^ 2 → b ξ = 1
  sep : τ + 2 * ρ < r

structure Band (i : Fin k) (p : P k) (s τ ρ d : ℝ) (y : Space) : Prop where
  hy : ‖y‖ ≤ ρ
  hi : p i = fun μ => (y μ : ℂ)
  hs : |s| ≤ τ
  hp : p ∈ tube k
  room : ∀ t : ℝ, |t| ≤ d → ∀ z ∈ arc, Room i (curve p s t z)

variable {i : Fin k} {u : Fin k → V} {p : P k} {s τ ρ r d : ℝ} {y : Space}
  {J : Fin 4 → V} {D : V →ₗ[ℂ] V} {b : X → ℝ}

/-- At the centre of the strip the insertion time is real. -/
theorem ev_zero (a s : ℝ) (ξ : X) :
    ev ξ ((0:ℝ) + (a:ℂ)*I*s) = fun μ => ((mk (a*s) ξ μ : ℝ) : ℂ) := by
  funext μ
  induction μ using Fin.lastCases with
  | last =>
    simp [show Fin.last 3 = 3 from rfl]
    ring_nf
    simp [I_sq]
  | cast => simp

/-- All spatial derivative terms have a common value along the whole arc. -/
theorem spatial_good (H : Data o G T J D b τ ρ r) (B : Band i p s τ ρ d y)
    (u : Fin k → V) (μ : Fin 4) {z : ℂ} (hz : z ∈ arc) {t : ℝ} (ht : |t| ≤ d)
    {ξ : X} (hx : ξ ∈ tsupport (db b μ)) :
    Good o T (J μ) i u (curve p s t z,ξ) := by
  have hr := B.room t ht z hz
  obtain ⟨a,ha,rfl⟩ := hz
  by_cases h : t = 0
  · subst t
    have spc := spacelike H.sep B.hy B.hs ha (outside H.unit μ hx)
    obtain ⟨N,F,ho,hm,hd,hl,hu⟩ := H.exchange V o G H.E T H.W H.R H.C (J μ) (H.odd μ)
      k i u _ _ _ hr.1 (along_at B.hi a) spc
    apply good_wall hr ho _ hd hl hu
    simpa only [pair, curve, ev_zero] using hm
  · apply good_off H.W hr (along_flat B.hi _ _ _)
    rw [curve_gap B.hi]
    simpa using h

/-- A single compact bound controls all spatial derivative integrands in the strip. -/
theorem bound (H : Data o G T J D b τ ρ r) (i : Fin k) (u : Fin k → V)
    {K : Set (P k)} (hk : IsCompact K)
    (hb : ∀ p ∈ K, ∀ s ∈ Icc (-τ) τ, ∃ y, Band i p s τ ρ d y) (μ : Fin 4) :
    ∃ M : ℝ, ∀ p ∈ K, ∀ s ∈ Icc (-τ) τ, ∀ t : ℝ, |t| ≤ d →
      ∀ ξ ∈ tsupport (db b μ), ‖(db b μ ξ : ℂ) * valAt o T (J μ) i u p s I (t,ξ)‖ ≤ M := by
  let A := K ×ˢ Icc (-τ) τ ×ˢ Icc (-d) d ×ˢ tsupport (db b μ)
  have ka : IsCompact A := hk.prod (isCompact_Icc.prod (isCompact_Icc.prod (db_compact H.compact μ)))
  let f : P k × ℝ × ℝ × X → Q k := fun w => (w.1, w.2.2.1 + I * w.2.1)
  have cf : Continuous f := by unfold f; fun_prop
  let g : P k × ℝ × ℝ × X → X := fun w => w.2.2.2
  have cg : Continuous g := continuous_snd.snd.snd
  have flat (w) (hw : w ∈ A) : Flat i (f w) := by
    obtain ⟨y,B⟩ := hb w.1 hw.1 w.2.1 hw.2.1
    intro a
    simp [f,B.hi]
  let F := fun w => (db b μ (g w) : ℂ) * joined o T (J μ) i u (f w) (g w)
  have c : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_iff_continuousAt.mpr
    intro w
    obtain ⟨y,B⟩ := hb w.val.1 w.property.1 w.val.2.1 w.property.2.1
    have good : Good o T (J μ) i u (f w,g w) := by
      have e := spatial_good H B u μ arc_I (abs_le.mpr w.property.2.2.1) w.property.2.2.2
      simpa only [curve,along_I,f,g] using e
    exact (continuous_ofReal.comp ((db_cont H.smooth μ).comp (cg.comp continuous_subtype_val))).continuousAt.mul
      (joined_cont (a:=w) (cf.comp continuous_subtype_val) (cg.comp continuous_subtype_val)
        (fun a => flat _ a.property) good)
  obtain ⟨M,hM⟩ := ka.exists_bound_of_continuousOn c
  refine ⟨M,fun p hp s hs t ht ξ hx => ?_⟩
  simpa only [F,f,g,valAt,curve,along_I] using hM (p,s,t,ξ) ⟨hp,hs,abs_le.mp ht,hx⟩

end TargetReconstruction.Flux.Jump
end
