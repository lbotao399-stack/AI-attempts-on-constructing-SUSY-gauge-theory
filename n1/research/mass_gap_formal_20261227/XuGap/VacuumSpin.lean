import XuGap.VacuumPush

/-!
# The spin representation and ordinary Lorentz covariance of the axial current
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem weyl_pair_continuous {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y) :
    Continuous fun v : WeylPair × WeylPair => J v.1 v.2 := by
  let T : WeylPair →ₗ[ℂ] WeylPair →L[ℂ] Y :=
    (LinearMap.toContinuousLinearMap : (WeylPair →ₗ[ℂ] Y) ≃ₗ[ℂ] _).toLinearMap.comp J
  exact (T.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd

/-- The continuous Weyl lifts of the physical group. They cover the determinant-one
matrices. The final equality specifies the original field transformation on labels. -/
structure AxialSpin (a : MultipletLabels X F) where
  spin : L →* Module.End ℂ WeylPair
  continuous : ∀ u, Continuous fun g => spin g u
  covers : ∀ M, unitSpin M → ∃ g, spin g = M
  symbol : ∀ g k u z, momentumPair (X.action.four g k) (spin g u) (dottedMap (spin g) z) =
    momentumPair k u z
  field : ∀ g u z, a.Transforms g (F.axialTest u z)
    (F.axialTest (spin g u) (dottedMap (spin g) z))

variable {a} (b : AxialSpin a)

def AxialSpin.row (g : L) (v : WeylPair × WeylPair) :=
  (b.spin g v.1,dottedMap (b.spin g) v.2)

theorem AxialSpin.row_one (v : WeylPair × WeylPair) : b.row 1 v = v := by
  simp [AxialSpin.row,dottedMap]

theorem AxialSpin.row_mul (g l : L) (v : WeylPair × WeylPair) :
    b.row (g*l) v = b.row g (b.row l v) := by
  simp [AxialSpin.row,dottedMap]

theorem AxialSpin.row_cont (g : L) : Continuous (b.row g) :=
  ((b.spin g).continuous_of_finiteDimensional.comp continuous_fst).prodMk
    ((dottedMap (b.spin g)).continuous_of_finiteDimensional.comp continuous_snd)

theorem AxialSpin.cont_row (v : WeylPair × WeylPair) :
    Continuous fun g => b.row g v :=
  (b.continuous _).prodMk (b.continuous (conj v.2)).star

theorem AxialSpin.inverse_pair (g : L) (k : Momentum) (v : WeylPair × WeylPair) :
    momentumPair (X.action.four g k) v.1 v.2 =
      momentumPair k (b.row g⁻¹ v).1 (b.row g⁻¹ v).2 := by
  have h := b.symbol g k (b.row g⁻¹ v).1 (b.row g⁻¹ v).2
  change momentumPair _ (b.row g (b.row g⁻¹ v)).1 (b.row g (b.row g⁻¹ v)).2 = _ at h
  rwa [← b.row_mul,mul_inv_cancel,b.row_one] at h

#print axioms XuGap.weyl_pair_continuous
#print axioms XuGap.AxialSpin.row_one
#print axioms XuGap.AxialSpin.row_mul
#print axioms XuGap.AxialSpin.row_cont
#print axioms XuGap.AxialSpin.cont_row
#print axioms XuGap.AxialSpin.inverse_pair

end XuGap
