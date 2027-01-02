import Su2Schur.Scalar
import Su2Joint.Recursion

/-! Contract the translated centered fine field while keeping every coarse variable. The inverse of the fine precision has the opposite sign from the ordered two-point function. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable {H : Op l}

def form (H : Op l) : LinearMap.BilinForm ℂ (Test (Slot l)) :=
  Occupied.pairing.comp H.vecMulLinear

theorem alternating (hh : Hᵀ = -H) (u : Test (Slot l)) : form H u u = 0 := by
  change u ᵥ* H ⬝ᵥ u = 0
  have hw : u ᵥ* H ⬝ᵥ u = -(u ᵥ* H ⬝ᵥ u) := by
    conv_lhs => rw [dotProduct_comm,← Matrix.mulVec_transpose,hh,Matrix.neg_mulVec,dotProduct_neg,
      Matrix.dotProduct_mulVec]
  exact (mul_eq_zero.mp (show (2:ℂ) * (u ᵥ* H ⬝ᵥ u) = 0 by
    rw [two_mul,← sub_neg_eq_add,← hw,sub_self])).resolve_left (by norm_num)

theorem lift_skew (hh : Hᵀ = -H) :
    (-form H).toQuadraticMap = (0 : QuadraticForm ℂ (Test (Slot l))) - 0 := by
  ext u
  change -form H u u = _
  rw [alternating hh,neg_zero,sub_zero]
  rfl

/-- Induction through Gaussian normal ordering. The extra derivative cancels
the contraction of the first source row against every subsequent row. -/
theorem normal_induction (hh : Hᵀ = -H) (P : Bra (Slot l) → Prop)
    (one : P 1) (plus : ∀ p q, P p → P q → P (p + q))
    (scale : ∀ (z : ℂ) p, P p → P (z • p))
    (step : ∀ u p, P p → P (gen u * p + contractLeft (form H u) p))
    (p : Bra (Slot l)) : P p := by
  obtain ⟨q,rfl⟩ := (changeFormEquiv (lift_skew hh)).surjective p
  change P (changeForm (lift_skew hh) q)
  induction q using CliffordAlgebra.left_induction with
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,changeForm_one]
    exact scale z _ one
  | add p q hp hq =>
    rw [map_add]
    exact plus _ _ hp hq
  | ι_mul p u hp =>
    rw [changeForm_ι_mul,show (-form H) u = -(form H u) from rfl,
      map_neg,LinearMap.neg_apply,sub_neg_eq_add]
    exact step _ _ hp

variable (n : ℕ)

def splitForm (H : Op l) : LinearMap.BilinForm ℂ (Split l (Slot n)) :=
  (form H).comp (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _)

theorem split_skew (hh : Hᵀ = -H) :
    (splitForm n H).toQuadraticMap = (0 : QuadraticForm ℂ (Split l (Slot n))) - 0 := by
  ext u
  change form H u.1 u.1 = _
  rw [alternating hh,sub_zero]
  rfl

def centered (hh : Hᵀ = -H) : Joint.Polynomial l (Slot n) →ₗ[ℂ] Bra (Slot n) :=
  (ExteriorAlgebra.map (LinearMap.snd ℂ _ _)).toLinearMap.comp (changeForm (split_skew n hh))

theorem centered_one (hh : Hᵀ = -H) : centered n hh 1 = 1 := by
  simp only [centered,LinearMap.comp_apply,changeForm_one,AlgHom.toLinearMap_apply,map_one]

variable {n}

theorem centered_step (hh : Hᵀ = -H) (w : Split l (Slot n)) (p : Joint.Polynomial l (Slot n)) :
    centered n hh (ι _ w * p) = gen w.2 * centered n hh p -
      centered n hh (contractLeft (splitForm n H w) p) := by
  have h := changeForm_ι_mul (split_skew n hh) w p
  rw [← changeForm_contractLeft] at h
  simp only [centered,LinearMap.comp_apply,h,AlgHom.toLinearMap_apply,map_sub,map_mul,
    ExteriorAlgebra.map_apply_ι]
  rfl

def affine (M : Matrix (Slot l) (Slot n) ℂ) : Test (Slot l) →ₗ[ℂ] Split l (Slot n) :=
  LinearMap.id.prod M.vecMulLinear

def source (hh : Hᵀ = -H) (M : Matrix (Slot l) (Slot n) ℂ) :
    Bra (Slot l) →ₗ[ℂ] Bra (Slot n) :=
  (centered n hh).comp (ExteriorAlgebra.map (affine M)).toLinearMap

theorem source_one (hh : Hᵀ = -H) (M : Matrix (Slot l) (Slot n) ℂ) :
    source hh M 1 = 1 := by
  change centered n hh (ExteriorAlgebra.map (affine M) 1) = _
  rw [map_one,centered_one]

theorem source_rule (hh : Hᵀ = -H) (M : Matrix (Slot l) (Slot n) ℂ)
    (u : Test (Slot l)) (q : Bra (Slot l)) :
    source hh M (gen u * q) = gen (u ᵥ* M) * source hh M q -
      source hh M (contractLeft (form H u) q) := by
  change centered n hh (ExteriorAlgebra.map (affine M) (gen u * q)) = _
  rw [map_mul,gen,ExteriorAlgebra.map_apply_ι,centered_step,delete_linear]
  rfl

end XuGap.Su2Construction.Schur
end
