import Step05ActualNativeMatrixGaugeQuotient432
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Transfer fixed finite-cell sup-norm lower to the squared
Euclidean energy, with only cell cardinality, never coarse volume. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {I J K:Type}[Fintype I][Fintype J][Fintype K]

theorem rawTopNativeCellEnergyBound432(v:I→ℂ):∑i,‖v i‖^2≤(Fintype.card I:ℝ)*‖v‖^2:=by
  calc
    _≤∑i:I,‖v‖^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
    _=_:=by simp

theorem rawTopNativeCellSupEnergyBound432(v:I→ℂ):‖v‖^2≤∑i,‖v i‖^2:=by
  have h0:0≤∑i:I,‖v i‖^2:=by positivity
  have h:‖v‖≤Real.sqrt (∑i:I,‖v i‖^2):=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply Real.le_sqrt_of_sq_le
    have hs : ‖v i‖^2≤∑j:I,‖v j‖^2:=Finset.single_le_sum (f:=fun j:I=>‖v j‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
    exact hs
  rw [←Real.sq_sqrt h0]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem rawTopNativeCellQuotientEnergy432(v:I→ℂ)(w:K→ℂ)(B:ℝ)(hB:0≤B)(h:‖v‖≤B*‖w‖):
    ∑i,‖v i‖^2≤((Fintype.card I:ℝ)*B^2)*(∑j,‖w j‖^2):=by
  calc
    _≤(Fintype.card I:ℝ)*‖v‖^2:=rawTopNativeCellEnergyBound432 v
    _≤(Fintype.card I:ℝ)*(B*‖w‖)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity)
    _=((Fintype.card I:ℝ)*B^2)*‖w‖^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_left (rawTopNativeCellSupEnergyBound432 w) (by positivity)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCellQuotientEnergy432
