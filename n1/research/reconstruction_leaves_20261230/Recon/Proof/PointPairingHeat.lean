import Recon.Proof.Boundary
import Recon.Proof.WordHeat

/-! # Tools for `PointPairing`: the heat operators on the vectors at complex points

A continuous, weakly holomorphic function is holomorphic in the norm, by the integral formula of Cauchy. So `t ↦ A k V (z + t)` is the continuation of
`t ↦ e^{itH} A k V z`, and `heat_of_continuation` gives `e^{-σH} A k V z = A k V (z + iσ)`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate Real
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.Pairing

/-- Continuous and weakly holomorphic is holomorphic. -/
theorem strong_of_weak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {u : ℂ → H} {U : Set ℂ} (oU : IsOpen U)
    (c : ContinuousOn u U) (d : ∀ v : H, DifferentiableOn ℂ (fun z => ⟪v, u z⟫_ℂ) U) : DifferentiableOn ℂ u U := by
  intro a ha
  obtain ⟨r, r0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (oU.mem_nhds ha)
  have sp : Metric.sphere a r ⊆ U := Metric.sphere_subset_closedBall.trans hr
  have ci : CircleIntegrable u a r := (c.mono sp).circleIntegrable r0.le
  have ps := hasFPowerSeriesOn_cauchy_integral (R := ⟨r, r0.le⟩) ci r0
  refine DifferentiableAt.differentiableWithinAt (ps.hasFPowerSeriesAt.differentiableAt.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds a r0] with w hw
  have k : CircleIntegrable (fun z => (z - w)⁻¹ • u z) a r := by
    refine ContinuousOn.circleIntegrable r0.le (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun z hz e => ?_) (c.mono sp))
    rw [sub_eq_zero.mp e] at hz
    exact (Metric.mem_ball.mp hw).ne (Metric.mem_sphere.mp hz)
  refine ext_inner_left ℂ fun v => ?_
  have h := ((d v).mono hr).diffContOnCl_ball (c := a) (R := r) subset_rfl |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw
  rw [← h, inner_smul_right, smul_eq_mul]
  congr 1
  have q := (innerSL ℂ v).intervalIntegral_comp_comm k.out
  simp only [circleIntegral]
  refine Eq.trans ?_ q
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [innerSL_apply, inner_smul_right, smul_eq_mul]

/-- If `G` is holomorphic, so is `z ↦ conj (G (conj z))`. -/
theorem conj_conj {k : ℕ} {G : (Fin k → Fin 4 → ℂ) → ℂ} {z : Fin k → Fin 4 → ℂ} (h : DifferentiableAt ℂ G (star z)) :
    DifferentiableAt ℂ (fun z => conj (G (star z))) z := by
  let L : (Fin k → Fin 4 → ℂ) →L[ℂ] ℂ :=
    { toFun := fun v => conj (fderiv ℂ G (star z) (star v))
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp [star_smul]
      cont := Complex.continuous_conj.comp ((fderiv ℂ G (star z)).continuous.comp continuous_star) }
  have a : HasFDerivAt (fun z : Fin k → Fin 4 → ℂ => star z) ((starL' ℝ : (Fin k → Fin 4 → ℂ) ≃L[ℝ] _) : _ →L[ℝ] _) z :=
    (starL' ℝ : (Fin k → Fin 4 → ℂ) ≃L[ℝ] _).hasFDerivAt
  have b := ((h.hasFDerivAt.restrictScalars ℝ).comp z a).star
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) b (by ext v; rfl)).differentiableAt

variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- The heat operators move the points in imaginary time. -/
theorem heatPoints (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) {k : ℕ} (V : Fin k → T.L) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k)
    {σ : ℝ} (hσ : 0 < σ) : Band.smear T.U (κ σ) (A k V z : T.H) = A k V (upAll σ z) := by
  let u : ℂ → T.H := fun t => A k V (shift z t)
  have m : Set.MapsTo (shift z) {t : ℂ | 0 ≤ t.im} (tubeP k) := fun t ht => shift_mem hz ht
  have c : ContinuousOn u {t | 0 ≤ t.im} := (hA.cont k V).comp (shift_diff z).continuous.continuousOn m
  have d : DifferentiableOn ℂ u {t | 0 < t.im} := by
    refine strong_of_weak (isOpen_lt continuous_const Complex.continuous_im) (c.mono fun t (ht : 0 < t.im) => ht.le) fun v => ?_
    exact (hA.hol k V v).comp (shift_diff z).differentiableOn fun t (ht : 0 < t.im) => m ht.le
  refine (heat_of_continuation T.U hT.spectrum hκ c d (fun t => ?_) hσ).symm
  have e : shift z t = fun j μ => z j μ + ((t • e0 : E4) μ : ℂ) := by
    funext j μ
    by_cases h : μ = 0 <;> simp [shift, h, e0]
  simp only [u]
  rw [e, ← hA.trans k V (t • e0) z hz]

end Recon.Pairing
