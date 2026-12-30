import OsRealClaim

/-!
# A nonzero fixed vector puts one in the spectrum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A : H →L[ℂ] H}

theorem fixed_in_spectrum {v : H} (hv : A v = v) (nz : v ≠ 0) :
    (1 : ℂ) ∈ spectrum ℂ A := by
  intro d
  have u : IsUnit (algebraMap ℂ _ 1 - A) := d
  obtain ⟨B,b⟩ := u.exists_left_inv
  have y : (algebraMap ℂ _ 1 - A) v = 0 := by
    rw [map_one,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,hv,sub_self]
  have z := congrArg (fun T : H →L[ℂ] H => T v) b
  change B ((algebraMap ℂ _ 1 - A) v) = (1 : H →L[ℂ] H) v at z
  rw [y,map_zero,ContinuousLinearMap.one_apply] at z
  exact nz z.symm

#print axioms OsReflection.fixed_in_spectrum
end OsReflection
