import FdHeatQuadratic

/-!
# Quadratic remainder for the translation of any vector at positive heat
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

open GoT.CalculusLaws

theorem translation_error (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) (x : E4) :
    ‖T.U.trans x (B.read (heat t) v) - B.read (heat t) v - derivative B h v x‖ ≤
      (3 * (4 * (t/2)⁻¹)^2 * ‖v‖) * ‖x‖^2 := by
  have b1 := mul_bdd (character_bdd x) (heat_bdd h.le)
  have b2 := mul_bdd (const_bdd (-1)) (heat_bdd h.le)
  have b3 := mul_bdd (const_bdd (-1)) (slope_bdd h x)
  have e : T.U.trans x (B.read (heat t) v) - B.read (heat t) v - derivative B h v x =
      B.read (fun p => (character x p * heat t p + (-1)*heat t p) + (-1)*slope t x p) v := by
    rw [B.add _ _ (add_bdd b1 b2) b3,B.add _ _ b1 b2,B.smul _ _ (heat_bdd h.le),
      B.smul _ _ (slope_bdd h x),B.mul _ _ (character_bdd _) (heat_bdd h.le)]
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,neg_one_smul,sub_eq_add_neg]
    rw [← B.trans]
    rfl
  rw [e]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (cone_bound B (add_bdd (add_bdd b1 b2) b3) (C := 3 * (4 * (t/2)⁻¹)^2 * ‖x‖^2)
      (by positivity) fun p hp => ?_) (norm_nonneg v))).trans (le_of_eq (by ring))
  rw [slope,Set.indicator_of_mem hp,
    show (character x p * heat t p + (-1)*heat t p) + (-1)*(phase x p * heat t p) =
      (character x p - 1 - phase x p) * heat t p from by ring]
  exact weighted_remainder h x hp

#print axioms FieldReconstruction.translation_error
end FieldReconstruction
