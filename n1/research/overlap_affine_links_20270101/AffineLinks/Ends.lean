import AffineLinks.Cost

/-! Distances to both carried endpoints, with the exact interpolation weights. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable (u v : SU2) (t : ℝ)

theorem gap_symm : gap u v = gap v u := norm_sub_rev _ _

theorem from_low (ht : 0 ≤ t) :
    ‖segment u v t - fundamental u‖ = t * gap u v := by
  have e : segment u v t - fundamental u = t • (fundamental v - fundamental u) := by
    unfold segment blend
    module
  rw [e,norm_smul,Real.norm_of_nonneg ht,norm_sub_rev,gap]

theorem from_high (ht : t ≤ 1) :
    ‖segment u v t - fundamental v‖ = (1-t)*gap u v := by
  have e : segment u v t - fundamental v = (1-t) • (fundamental u - fundamental v) := by
    unfold segment blend
    module
  rw [e,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht),gap]

theorem low (ht : t ∈ Icc (0:ℝ) 1) (d : gap u v ≤ 1) :
    gap (point u v t) u ≤ t*(gap u v+(gap u v)^2) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (segment u v t) _).trans
  refine (add_le_add (normalize_cost u v t ht d) (from_low u v t ht.1).le).trans ?_
  unfold loss
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (gap u v))]

theorem high (ht : t ∈ Icc (0:ℝ) 1) (d : gap u v ≤ 1) :
    gap (point u v t) v ≤ (1-t)*(gap u v+(gap u v)^2) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (segment u v t) _).trans
  refine (add_le_add (normalize_cost u v t ht d) (from_high u v t ht.2).le).trans ?_
  unfold loss
  nlinarith [mul_nonneg (sq_nonneg (1-t)) (sq_nonneg (gap u v))]

end AffineLinks

#print axioms AffineLinks.gap_symm
#print axioms AffineLinks.from_low
#print axioms AffineLinks.from_high
#print axioms AffineLinks.low
#print axioms AffineLinks.high
