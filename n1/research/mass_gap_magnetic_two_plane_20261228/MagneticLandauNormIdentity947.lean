import XuGap.MagneticLandauUnwrappedMoments947
namespace XuGap.MagneticLandauNormIdentity947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.MagneticLandauUnwrappedMoments947 XuGap.MagneticLandauFourier947 XuGap.MagneticLandauResidue947

def magMeasure : Measure (ℝ×UnitAddCircle) :=
  (volume.restrict (Ico (0:ℝ) 1)).prod AddCircle.haarAddCircle

/-- Parseval plus original magnetic seam gives exact *joint* L² density
norm identity on the unit rectangle and the direct sum of residue lines. -/
theorem residue_joint_norm_identity (m:ℕ) (hm:0 < m)
    (u:ℝ→UnitAddCircle→ℂ)
    (hu:Continuous (fun z:ℝ×UnitAddCircle => u z.1 z.2))
    (hc:∀ k:ℤ, Continuous (magneticCoeff u k))
    (hseam:∀ x y, u (x+1) y=fourier (m:ℤ) y*u x y) :
    (∑' r:Fin m, ∫⁻ t, ENNReal.ofReal (‖magneticCoeff u (r.val:ℤ) t‖^2)) =
      ∫⁻ z, ENNReal.ofReal (‖u z.1 z.2‖^2) ∂magMeasure := by
  calc
    _ = ∑' k:ℤ, ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u k x‖^2) := by
      simp_rw [lintegral_integer_intervals (fun t => ENNReal.ofReal (‖magneticCoeff u _ t‖^2)),
        magnetic_residue_interval m u hc hseam]
      calc
        _ = ∑' p:Fin m×ℤ, ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u (modeIndex m p) x‖^2) :=
          (ENNReal.tsum_prod' (f:=fun p:Fin m×ℤ => ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u (modeIndex m p) x‖^2))).symm
        _ = _ := Equiv.tsum_eq (modeEquiv m hm) (fun k => ∫⁻ x in Ico (0:ℝ) 1, ENNReal.ofReal (‖magneticCoeff u k x‖^2))
    _ = ∫⁻ x in Ico (0:ℝ) 1, ∑' k:ℤ, ENNReal.ofReal (‖magneticCoeff u k x‖^2) :=
      (lintegral_tsum (fun k => ((hc k).norm.pow 2).measurable.ennreal_ofReal.aemeasurable)).symm
    _ = ∫⁻ x in Ico (0:ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖u x y‖^2) ∂AddCircle.haarAddCircle := by
      apply lintegral_congr
      intro x
      let v:C(UnitAddCircle,ℂ) := ⟨u x,hu.curry_right⟩
      change ∑' k:ℤ, ENNReal.ofReal (‖fourierCoeff v k‖^2) = _
      rw [magnetic_parseval_ENN]
      exact ofReal_integral_eq_lintegral_ofReal
        ((v.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall (fun y => sq_nonneg ‖v y‖))
    _ = _ := by
      unfold magMeasure
      exact (lintegral_prod _ ((hu.norm.pow 2).measurable.ennreal_ofReal.aemeasurable)).symm

end
end XuGap.MagneticLandauNormIdentity947
#print axioms XuGap.MagneticLandauNormIdentity947.residue_joint_norm_identity
