import OriginalActualThreeListCompleteWick851
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Actual Curvature (5),(6) corrected compression inverse. The
residual is the true grouped complete path difference, priced before
numeric entries are summed. The solution uses its literal Neumann
path powers, not an independent inverse row assumption. -/
namespace OriginalActualCompressionInversePath851
open OriginalActualCompletePathMatrix948 XuGap.ActualThreeListCompleteWick851
open scoped BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
variable {n:Type}[Fintype n][DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem signedEntryPrice {i j:Type}(A:PathMatrix i j)(hw:weightGEOne A)(x:i)(y:j):
    ‖signed A x y‖≤absPrice A x y:=by
  letI:=A.finite x y
  unfold signed absPrice
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _=>le_mul_of_one_le_right (norm_nonneg _) (hw x y p)))

theorem signedRowOperator (A:PathMatrix n n)(r:ℝ)(hr:0≤r)(hw:weightGEOne A)(hA:PathRow A r):‖signed A‖≤r:=by
  lift r to NNReal using hr
  change (‖signed A‖₊:ℝ)≤(r:ℝ)
  rw [NNReal.coe_le_coe,Matrix.linfty_opNNNorm_def]
  apply Finset.sup_le (fun i _=>?_)
  change (∑j,‖signed A i j‖₊)≤r
  apply NNReal.coe_le_coe.mp
  push_cast
  exact (Finset.sum_le_sum (fun j _=>signedEntryPrice A hw i j)).trans (hA i)

def correctedInversePath (A E:PathMatrix n n)(k:ℕ):PathMatrix n n:=mulPath A (neumannPath E k)

theorem actualCorrectedInverseResidual (Z A E:PathMatrix n n)(k:ℕ)
    (hE:signed E=1-signed Z*signed A):
    signed Z*signed (correctedInversePath A E k)=1-(signed E)^(k+1):=by
  rw [correctedInversePath,signed_mulPath,←Matrix.mul_assoc,show signed Z*signed A=1-signed E by rw [hE]; abel]
  exact neumannPath_residual E k

theorem actualCorrectedInversePrice (A E:PathMatrix n n)(a q:ℝ)(ha:0≤a)(hq:0≤q)(hql:q<1)
    (hA:PathBoth A a)(hE:PathBoth E q)(k:ℕ):PathBoth (correctedInversePath A E k) (a/(1-q)):=by
  have h:=pathBoth_mul A (neumannPath E k) a (1/(1-q)) ha (by positivity) hA (neumannPathBoth E q hq hql hE k)
  simpa [correctedInversePath,div_eq_mul_inv] using h

theorem signedNeumannFinite (E:PathMatrix n n)(k:ℕ):
    signed (neumannPath E k)=∑ j∈Finset.range (k+1),(signed E)^j:=by
  induction k with
  | zero=>simp [neumannPath,unitPath_signed]
  | succ k ih=>
    rw [neumannPath,signed_addPath,unitPath_signed,signed_mulPath,ih,Matrix.mul_sum]
    simp_rw [←pow_succ']
    rw [Finset.sum_range_succ' (f:=fun j:ℕ=>signed E ^ j) (k+1),pow_zero,add_comm]

theorem actualCorrectedInverseConverges [Nonempty n](Z A E:PathMatrix n n)(q:ℝ)(hq:0≤q)(hql:q<1)
    (hw:weightGEOne E)(hrow:PathRow E q)(hE:signed E=1-signed Z*signed A)(hZ:IsUnit (signed Z)):
    Filter.Tendsto (fun k=>signed (correctedInversePath A E k)) Filter.atTop (𝓝 ((signed Z)⁻¹)):=by
  have hN:‖signed E‖<1:=(signedRowOperator E q hq hw hrow).trans_lt hql
  have hs:Filter.Tendsto (fun k=>∑j∈Finset.range (k+1),(signed E)^j) Filter.atTop (𝓝 (Ring.inverse (1-signed E))):=by
    have h0:HasSum (fun k:ℕ=>(signed E)^k) (Ring.inverse (1-signed E)):=by
      rw [←geom_series_eq_inverse _ hN]
      exact (summable_geometric_of_norm_lt_one hN).hasSum
    exact h0.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hs':Filter.Tendsto (fun k=>signed A*∑j∈Finset.range (k+1),(signed E)^j) Filter.atTop (𝓝 (signed A*Ring.inverse (1-signed E))):=tendsto_const_nhds.mul hs
  have he:signed A*Ring.inverse (1-signed E)=(signed Z)⁻¹:=by
    have hz:signed Z*(signed A*Ring.inverse (1-signed E))=1:=by
      rw [←Matrix.mul_assoc,show signed Z*signed A=1-signed E by rw [hE]; abel,
          ←geom_series_eq_inverse _ hN]
      exact mul_neg_geom_series (signed E) hN
    have hZinv:(signed Z)⁻¹*signed Z=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ)
    calc
      _= ((signed Z)⁻¹*signed Z)*(signed A*Ring.inverse (1-signed E)):=by rw [hZinv,one_mul]
      _=_:=by rw [Matrix.mul_assoc,hz,Matrix.mul_one]
  rw [he] at hs'
  simpa only [correctedInversePath,signed_mulPath,signedNeumannFinite] using hs'

end
end OriginalActualCompressionInversePath851
#print axioms OriginalActualCompressionInversePath851.signedEntryPrice
#print axioms OriginalActualCompressionInversePath851.signedRowOperator
#print axioms OriginalActualCompressionInversePath851.actualCorrectedInverseResidual
#print axioms OriginalActualCompressionInversePath851.actualCorrectedInversePrice
#print axioms OriginalActualCompressionInversePath851.actualCorrectedInverseConverges
