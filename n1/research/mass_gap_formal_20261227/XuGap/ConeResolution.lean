import XuGap.ConeCoordinates

/-!
# Removing the null component of a vacuum vector at a fixed energy
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

open scoped ENNReal

theorem band_of_null {ν : Measure Momentum} {E : ℝ}
    (h : ν {k | massPolynomial k = 0} = 0) :
    (ν.restrict (forwardCut E)) Set.univ ≤ (ν.restrict (forwardCut E)) (timelikeCut E) := by
  have e : forwardCut E ⊆ timelikeCut E ∪ {k | massPolynomial k = 0} := by
    rintro k ⟨ha,hb,hc⟩
    rcases hc.eq_or_lt with r|r
    · exact Or.inr r.symm
    exact Or.inl ⟨ha,hb,sub_pos.mp r⟩
  have f : timelikeCut E ⊆ forwardCut E :=
    fun k ⟨ha,hb,hc⟩ => ⟨ha,hb,(sub_pos.mpr hc).le⟩
  rw [Measure.restrict_apply_univ, Measure.restrict_apply (timelikeCut_measurable E),
    Set.inter_eq_left.mpr f]
  refine (measure_mono e).trans ((measure_union_le _ _).trans ?_)
  rw [h,add_zero]

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {r : EnergyCut (G.P 0) B}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {E : ℝ}

theorem projection_fixed {U : H →L[ℂ] H}
    (hh : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ) (hi : ∀ x, U (U x) = U x)
    {x : H} (h : ENNReal.ofReal (‖x‖^2) ≤ ENNReal.ofReal (‖U x‖^2)) :
    U x = x := by
  have h' := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h
  have e : ⟪U x,x⟫_ℂ = ⟪U x,U x⟫_ℂ := by
    rw [← hh (U x) x,hi]
  have t := norm_sub_sq (𝕜 := ℂ) (U x) x
  rw [e,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re] at t
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg ‖U x - x‖] : ‖U x - x‖^2 = 0)))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {μ : Measure Momentum} {L : Momentum → V →ₗ[ℂ] Y} {j : JointInterior G r P}

/-- Joint spectral representation of vacuum vectors in bounded energy bands.
The same control measure and amplitudes work at every positive cutoff. -/
structure VacuumResolution (F : PointMultiplet G V τ) (j : JointInterior G r P)
    (o : D) (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H) (μ : Measure Momentum)
    (L : Momentum → V →ₗ[ℂ] Y) : Prop where
  total : ∀ x, j.μ x Set.univ = ENNReal.ofReal (‖x‖^2)
  cut : ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ v, j.μ (X v E o) =
    (spectralDensity μ (fun k => ‖L k v‖^2)).restrict (forwardCut E)
  deriv : ∀ u z v, ∀ᵐ k ∂μ, L k (F.rightHook.direction v u z) =
    (Complex.I * momentumPair k u z) • L k v

theorem VacuumResolution.fixed (c : VacuumResolution F j o X μ L) (he : 0 < E)
    (hu : E ≤ 1) {v : V} (h : ∀ᵐ k ∂μ, massPolynomial k = 0 → L k v = 0) :
    P E (X v E o) = X v E o := by
  apply projection_fixed (j.hermitian E he) (j.idem E he)
  rw [← c.total,← j.mass E he,c.cut E he hu v]
  exact band_of_null (density_null h)

#print axioms XuGap.band_of_null
#print axioms XuGap.projection_fixed
#print axioms XuGap.VacuumResolution.fixed

end XuGap
