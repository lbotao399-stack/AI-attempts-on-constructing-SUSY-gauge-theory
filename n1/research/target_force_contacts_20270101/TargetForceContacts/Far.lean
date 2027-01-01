import TargetForceContacts.Charged

/-! Uniform equation estimate for a row of arbitrary extent, including nonconstant link-dependent coefficients. -/

namespace TargetForceContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
local notation "C₀" => onSpin (N := N) chargeConj
variable (cut : Paper.Lattice N) (V : GaugeField N)

theorem vector_bound (M : FieldOp N) (v : Component N → ℂ) (i : Component N)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∑ l, ‖v l‖^2 ≤ B^2) :
    ‖∑ l, M i l * v l‖ ≤ ‖M‖ * B := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  rw [WithLp.ofLp_toLp] at h
  have a := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at a
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ ‖M‖ * B)
  rw [mul_pow]
  have e := Finset.single_le_sum (f := fun j => ‖(M *ᵥ v) j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact e.trans (a.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))

theorem equation_bound (h : Regular V) (i : Component N) (v : Component N → ℂ)
    (m : ℕ) (d : ∀ l, v l ≠ 0 → 1 + m * 2 < separation i.1 l.1)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∑ l, ‖v l‖^2 ≤ B^2) :
    ‖∑ l, ((1 - overlap cut V) * C₀) i l * v l‖ ≤ 256 * rho^m * B := by
  have e : (∑ l, ((1 - overlap cut V) * C₀) i l * v l) =
      ∑ l, longPart cut V m i l * v l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hv' : v l = 0
    · simp [hv']
    rw [long_exact cut V h i l m (d l hv')]
  rw [e]
  exact (vector_bound _ _ _ hB hv).trans
    (mul_le_mul_of_nonneg_right (long_bound cut V h m) hB)

end
end TargetForceContacts

#print axioms TargetForceContacts.vector_bound
#print axioms TargetForceContacts.equation_bound
