import D4Bridge.MeanCompression

/-! The time average of the finite corner inherits the spatial bound. Only the input is restricted to the transverse rectangle. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
open scoped ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {F : CoreField S.resolution.smooth} {A B : H →L[ℂ] H} {d r R : ℝ} {e : GapScale}

    {m k : ℕ} {C K : ℝ} {D Y : ℝ → H →L[ℂ] H}
theorem slice_mean (h : SliceGrowth D m C) (a : SliceApprox X e r p D)
    (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    S.cut ((1+(n:ℝ))*e) * tableRight S e h (timeBump b) (n+1) =
      timeAverage b (actualTimeBand S ((1+(n:ℝ))*e) ((e:ℝ)⁻¹ • axis 0))
        (D (1+(n:ℝ))) := by
  obtain ⟨U,k,K,hu,g⟩ := a
  apply output_limit_mean h (fun i => (g i).1) hu
  intro i
  obtain ⟨u⟩ := (g i).2
  apply output_limit_mean (g i).1 u.growth u.limit
  exact fun j => smear_output (u.A j) e (u.growth j) (poly_regular (u.radius j).1) b n

theorem spatial_input_output (S : JointSpectrum H) (A : H →L[ℂ] H) (d : ℝ)
    {g : Spatial → ℂ} (hg : Integrable g) (v : H) :
    ‖∫ x, g x • S.transport (spaceVector x) (S.cut d * A) v‖ ≤
      ‖∫ x, g x • S.transport (spaceVector x) A v‖ := by
  have h := (S.cut d).le_of_opNorm_le (S.cut_band d).contraction
    (∫ x, g x • S.transport (spaceVector x) A v)
  rw [one_mul,← (S.cut d).integral_comp_comm (spatial_input_integrable S A hg v)] at h
  simp only [map_smul] at h
  simp_rw [← output_transport,ContinuousLinearMap.mul_apply]
  exact h

theorem mean_refined (w : WardLocality X.fields)
    (h : SliceGrowth D m C) (a : SliceApprox X e r true D)
    (b : ContDiffBump (0:ℝ)) (n : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j k l, j-i ≤ δ → l-k ≤ δ →
      ∀ (g : Spatial → ℂ), Continuous g → Integrable g → Integrable (fun x => ‖g x‖^2) →
      ∀ v : H, ‖∫ y, g y • S.transport (spaceVector y)
        (timeAverage b (actualTimeBand S ((1+(n:ℝ))*e) ((e:ℝ)⁻¹ • axis 0))
          (D (1+(n:ℝ))))
        (S.read (actualTransverseCropSymbol ((1+(n:ℝ))*e)
          (mul_nonneg (by positivity) e.property.1.le) i j k l) v)‖^2 ≤
        inputCost X m C b * ‖v‖^2 *
        (volume.real (closedBall (0:Spatial) (6*((e:ℝ)⁻¹*(r+b.rOut)))) * ∫ x, ‖g x‖^2) := by
  rw [← slice_mean h a b n]
  filter_upwards [slice_refined w h a b n] with δ hδ
  intro i j k l h₁ h₂ g hc hg hs v
  exact (pow_le_pow_left₀ (norm_nonneg _) (spatial_input_output S _ _ hg _) 2).trans
    (hδ i j k l h₁ h₂ g hc hg hs v)

#print axioms XuGap.NativeSchwartz.slice_mean
#print axioms XuGap.NativeSchwartz.spatial_input_output
#print axioms XuGap.NativeSchwartz.mean_refined
end XuGap.NativeSchwartz
