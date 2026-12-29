import XuGap.ActualOriginalCovarianceEigenFloor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {n:Type} [Fintype n] [DecidableEq n]
/-- Quantitative pointwise same standard noise estimate on each literal
selected coordinate, from actual covariance entries and actual PSD floors.
The finite cardinal factor is for the complete local selected marginal,
not an entire growing torus. -/
theorem actualCovarianceCoupledCoordinate (C D:Matrix n n ℝ)
    (hC:C.PosSemidef)(hD:D.PosSemidef)(κ ε:ℝ)(hκ:0≤κ)(hε:0≤ε)
    (hCL:(C-κ^2 • (1:Matrix n n ℝ)).PosSemidef)
    (hDL:(D-κ^2 • (1:Matrix n n ℝ)).PosSemidef)
    (hStep:∀ i j,|C i j-D i j|≤ε)(z:n→ℝ)(i:n):
    4*κ^2*((hC.sqrt-hD.sqrt).mulVec z i)^2≤
      ((Fintype.card n:ℝ)*ε)^2*(∑ j,(z j)^2):=by
  let S:=hC.sqrt
  let T:=hD.sqrt
  let X:=S-T
  have hL:=actualCovarianceSqrtLipschitz S T C D κ hκ hC.sqrt_mul_self hD.sqrt_mul_self
    (actualCovarianceSelectedRootFloor C hC κ hκ hCL)
    (actualCovarianceSelectedRootFloor D hD κ hκ hDL)
  have hB:actualCovarianceFrob (C-D) (C-D)≤((Fintype.card n:ℝ)*ε)^2:=by
    unfold actualCovarianceFrob
    calc
      _≤∑ _ : n,∑ _ : n,ε^2:=Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by
        simp only [Matrix.sub_apply,←pow_two]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hε] using hStep i j)
      _=_:=by simp [mul_pow];ring
  have hr:(∑ j,X i j^2)≤actualCovarianceFrob X X:=by
    unfold actualCovarianceFrob
    simp only [←pow_two]
    exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have hz:0≤∑ j,(z j)^2:=Finset.sum_nonneg fun j _=>sq_nonneg _
  have hc:(X.mulVec z i)^2≤(∑ j,X i j^2)*(∑ j,(z j)^2):=by
    simpa [Matrix.mulVec,dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j=>X i j) z
  change 4*κ^2*(X.mulVec z i)^2≤_
  calc
    _≤4*κ^2*((∑ j,X i j^2)*(∑ j,(z j)^2)):=mul_le_mul_of_nonneg_left hc (by positivity)
    _=(4*κ^2*(∑ j,X i j^2))*(∑ j,(z j)^2):=by ring
    _≤_:=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr (by positivity)).trans (hL.trans hB)) hz
#print axioms actualCovarianceCoupledCoordinate
end
end XuGap
