import Su2Construction.WickData

/-! The first-letter recursion contracts that letter with every
other position by the alternating left derivative. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {n k : ℕ}

open CliffordAlgebra
variable (z : ℂ) (u v : Test (Slot n)) (p : Bra (Slot n))

theorem wick_one (n : ℕ) (z : ℂ) : wick n z 1 = 1 :=
  changeForm_one (contact_alternating n z)

theorem wick_letter : wick n z (gen u) = gen u := changeForm_ι (contact_alternating n z) _

theorem wick_pair : wick n z (gen u * gen v) = gen u * gen v -
    (z * contactForm n u v) • (1 : Bra (Slot n)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact changeForm_ι_mul_ι (contact_alternating n z) u v

theorem wick_cancel : wick n (-z) (wick n z p) = p := by
  have he : wick n (-z) = (wick n z).symm := by
    rw [wick,wick,changeFormEquiv_symm]
    congr 1
    exact neg_smul z (contactForm n)
  rw [he,LinearEquiv.symm_apply_apply]

theorem wick_left : wick n z (gen u * p) =
    gen u * wick n z p - z • contractLeft (contactForm n u) (wick n z p) := by
  have h := changeForm_ι_mul (contact_alternating n z) u p
  rw [show (z • contactForm n) u = z • contactForm n u from rfl,map_smul,
    LinearMap.smul_apply] at h
  exact h

theorem wick_delete : contractLeft (contactForm n u) (wick n z p) =
    wick n z (contractLeft (contactForm n u) p) :=
  (changeForm_contractLeft (contact_alternating n z) _ _).symm

theorem wick_step : wick n z (gen u * p) =
    gen u * wick n z p - z • wick n z (contractLeft (contactForm n u) p) := by
  rw [wick_left,wick_delete]

theorem last_letter : p * gen u = gen u * involute p := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap a =>
    rw [AlgHom.commutes,Algebra.commutes]
  | add a b ha hb => rw [add_mul,map_add,mul_add,ha,hb]
  | ι_mul a t ha =>
    change gen t * a * gen u = gen u * involute (ι _ t * a)
    rw [mul_assoc,ha,map_mul,involute_ι,neg_mul,mul_neg,← mul_assoc,← mul_assoc]
    have h : gen t * gen u = -(gen u * gen t) :=
      eq_neg_iff_add_eq_zero.mpr (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [h,neg_mul]
    rfl

theorem delete_parity (d : Module.Dual ℂ (Test (Slot n))) :
    contractLeft d (involute p) = -involute (contractLeft d p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap a => rw [AlgHom.commutes,contractLeft_algebraMap,map_zero,neg_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add,neg_add]
  | ι_mul a t ha =>
    rw [map_mul,involute_ι,neg_mul,map_neg,contractLeft_ι_mul,ha,contractLeft_ι_mul,
      map_sub,map_smul,map_mul,involute_ι,mul_neg,neg_mul]

theorem delete_right (d : Module.Dual ℂ (Test (Slot n))) :
    contractLeft d (involute p) = -contractRight p d := by
  induction p using CliffordAlgebra.right_induction with
  | algebraMap c => rw [AlgHom.commutes,contractLeft_algebraMap,contractRight_algebraMap,neg_zero]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,LinearMap.add_apply,neg_add]
  | mul_ι t a ha =>
    change contractLeft d (involute (a * gen t)) = -contractRight (a * ι _ t) d
    rw [last_letter,map_mul,show involute (gen t) = -ι _ t from involute_ι t,neg_mul,involute_involute,map_neg,
      contractLeft_ι_mul,contractRight_mul_ι]
    have h := delete_parity a d
    rw [ha,neg_inj] at h
    have e := last_letter t (involute (contractLeft d a))
    rw [involute_involute] at e
    rw [h]
    exact congrArg (fun w => -(d t • a - w)) e.symm

theorem wick_parity : wick n z (involute p) = involute (wick n z p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c => rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smul,map_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    rw [map_mul,involute_ι,neg_mul,map_neg]
    change -wick n z (gen t * involute a) = involute (wick n z (gen t * a))
    rw [wick_left,wick_left,ha,delete_parity,map_sub,map_smul,map_mul]
    rw [gen,involute_ι,neg_mul,smul_neg,neg_sub]
    abel

theorem wick_right : wick n z (p * gen u) =
    wick n z p * gen u + z • contractRight (wick n z p) (contactForm n u) := by
  rw [last_letter,wick_left,wick_parity,delete_right,smul_neg,sub_neg_eq_add,last_letter]

end XuGap.Su2Construction
end
