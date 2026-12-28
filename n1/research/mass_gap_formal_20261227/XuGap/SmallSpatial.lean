import XuGap.SmallDilation
import XuGap.SpatialSpectrum

/-!
# Strong spatial continuity of the two time columns before localization
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : SpatialSpectrum H)

theorem SpatialSpectrum.tracking {g : Spatial → H} (hg : Continuous g) :
    Continuous fun y => T.U y (g y) := by
  rw [continuous_iff_continuousAt]
  intro y
  have a : Tendsto (fun t => T.U t (g t - g y)) (𝓝 y) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [T.iso]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hg.tendsto y)
  have b := a.add ((T.cont (g y)).tendsto y)
  simpa only [map_sub,sub_add_cancel,zero_add] using b

def SpatialSpectrum.paired (A : H →L[ℂ] H) (z x : H) (y : Spatial) :=
  (T.U y (A (T.U (-y) x)),T.U y z)

theorem SpatialSpectrum.paired_continuous (A : H →L[ℂ] H) (z x : H) :
    Continuous (T.paired A z x) :=
  (T.tracking (A.continuous.comp ((T.cont x).comp continuous_neg))).prodMk (T.cont z)

variable [CompleteSpace H] {V A : H →L[ℂ] H} {Ω z : H} {s : ℝ}
  {M : StarSubalgebra ℂ (H →L[ℂ] H)} {D : Submodule ℂ H}

/-- The actual compact spacetime smears, evaluated on a projected
input and on the vacuum. The time profile is already included in A,z. -/
structure PairedSmears (s : ℝ) (D : Submodule ℂ H) (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (V : H →L[ℂ] H) (Ω : H) (A : H →L[ℂ] H) (z : H) where
  core : H →ₗ[ℂ] D
  cut : ∀ x, (core x : H) = V x
  vacuum : D
  ground : (vacuum : H) = Ω
  smear : ContDiffBump (0:Spatial) → Module.End ℂ D
  dagger : ContDiffBump (0:Spatial) → Module.End ℂ D
  member : ∀ b, b.rOut < s → Nonempty (LocalGraph (smear b) M)
  adjoint : ∀ b, AdjointOnCore (smear b) (dagger b)
  represents : ∀ b, b.rOut < s → ∀ x,
    ((smear b (core x):H),(dagger b vacuum:H)) =
      ∫ y, b.normed volume y • T.paired A z x y

theorem PairedSmears.values (a : PairedSmears T s D M V Ω A z)
    (ht : T.U 0 = 1) (hs : 0 < s) (x : H) :
    SpatialValues M (V x) Ω (A x,z) := by
  refine ⟨T.paired A z x,s,hs,T.paired_continuous A z x,?_,?_⟩
  · simp [SpatialSpectrum.paired,ht]
  intro b hb
  rw [← a.represents b hb x]
  exact ⟨D,a.smear b,a.dagger b,a.core x,a.vacuum,a.member b hb,a.adjoint b,
    a.cut x,a.ground,rfl,rfl⟩

#print axioms XuGap.SpatialSpectrum.tracking
#print axioms XuGap.SpatialSpectrum.paired_continuous
#print axioms XuGap.PairedSmears.values

end XuGap
