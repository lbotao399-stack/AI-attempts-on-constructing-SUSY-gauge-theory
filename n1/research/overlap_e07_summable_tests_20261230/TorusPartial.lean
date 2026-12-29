import PeriodicModes

/-!
# Differentiate a translated Haar integral on the periodic box

The hypothesis is an ordinary pointwise partial derivative everywhere
along each translated coordinate line. Both entries are continuous.
-/
noncomputable section
open UnitAddTorus MeasureTheory Filter Topology
namespace E07.Review
variable {p : ℕ}

def IsPartial (j : Fin p) (f g : C(UnitAddTorus (Fin p), ℂ)) : Prop :=
  ∀ (x : UnitAddTorus (Fin p)) (t : ℝ),
    HasDerivAt (fun s : ℝ => f (x + axis j s)) (g (x + axis j t)) t

theorem coefficient_partial (j : Fin p) (f g : C(UnitAddTorus (Fin p), ℂ))
    (hf : IsPartial j f g) (v : Fin p → ℤ) :
    mFourierCoeff g v = waveNumber (v j) * mFourierCoeff f v := by
  let F := fun (t : ℝ) (x : UnitAddTorus (Fin p)) => mFourier (-v) x * f (x + axis j t)
  let G := fun (t : ℝ) (x : UnitAddTorus (Fin p)) => mFourier (-v) x * g (x + axis j t)
  have cf (t) : Continuous (F t) :=
    (mFourier (-v)).continuous.mul (f.continuous.comp (continuous_id.add continuous_const))
  have cg (t) : Continuous (G t) :=
    (mFourier (-v)).continuous.mul (g.continuous.comp (continuous_id.add continuous_const))
  have d : HasDerivAt (fun t => ∫ x, F t x) (∫ x, G 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (μ := volume) (x₀ := (0 : ℝ)) (ε := 1)
      (bound := fun _ => ‖g‖) one_pos
      (.of_forall fun t => (cf t).aestronglyMeasurable)
      ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cg 0).aestronglyMeasurable ?_ (integrable_const _) ?_).2
    · refine .of_forall fun x t _ => ?_
      dsimp [G]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mode_value_le _ _)).trans
        (g.norm_coe_le_norm _)
    · exact .of_forall fun x t _ => (hf x t).const_mul _
  have hzero : axis j 0 = 0 := by simp [axis]
  have h1 : mFourier v (axis j 0) = 1 := by simp [mode_axis]
  have e : HasDerivAt (fun t : ℝ => ∫ x, F t x)
      (waveNumber (v j) * mFourierCoeff f v) 0 := by
    have eq (t : ℝ) : (∫ x, F t x) = mFourier v (axis j t) * mFourierCoeff f v :=
      shifted_coefficient f v _
    simp_rw [eq]
    simpa only [zero_add, h1, mul_one] using
      (mode_translated_deriv v j 0 0).mul_const (mFourierCoeff f v)
  have eq0 : (∫ x, G 0 x) = mFourierCoeff g v := by
    rw [coefficient_integral]
    simp [G, hzero]
  rw [← eq0]
  exact d.unique e

#print axioms E07.Review.IsPartial
#print axioms E07.Review.coefficient_partial
end E07.Review
