import XuGap.SliceOrbit

/-!
# Two integrals of matrix elements of the bounded blocks

The time variable is shifted after the spatial integral. Both
changes use genuine Bochner integrability of the interval blocks.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

variable [CompleteSpace H]

theorem operator_inner_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {g : Y → H →L[ℂ] H} (h : Integrable g μ) (u v : H) :
    ⟪u,(∫ x, g x ∂μ) v⟫_ℂ = ∫ x, ⟪u,g x v⟫_ℂ ∂μ := by
  let R : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  exact (R.integral_comp_comm h).symm

variable {D : ℝ → H →L[ℂ] H} {C : ℝ} {m : ℕ}

theorem sliceMean_inner (w : FieldGrowth D 5 C m) (e : GapScale)
    (b : ContDiffBump (0:Spatial)) (f : TimeTest) (j k : ℕ) (t : ℝ) (u v : H) :
    ⟪u,sliceMean (spatialAverage S D b e) f j k t v⟫_ℂ =
      ∫ s : ℝ, ∫ y : Spatial, f (s-t) *
        ⟪u,(b.normed volume y • spatialBlock S D e j k s y) v⟫_ℂ := by
  rw [sliceMean,operator_inner_integral ((spatialOrbit S e b w).integrable f j k t),
    ← integral_add_right_eq_self (fun s : ℝ => ∫ y : Spatial, f (s-t) *
      ⟪u,(b.normed volume y • spatialBlock S D e j k s y) v⟫_ℂ) t]
  apply integral_congr_ae
  filter_upwards with s
  rw [add_sub_cancel_right,ContinuousLinearMap.smul_apply,inner_smul_right,
    spatialAverage,operator_inner_integral (spatialAverage_integrable S D b e j k (s+t)),
    integral_const_mul]

#print axioms XuGap.operator_inner_integral
#print axioms XuGap.sliceMean_inner

end XuGap
