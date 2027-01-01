import Su2Construction.WickContact

/-! Conjugation exchanges left and right deletions. Its minus sign
is the sign of the mass-one contraction under reflection. -/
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

open Torus
variable {n k : ℕ} [NeZero n]

open CliffordAlgebra
variable (z : ℂ) (u v : Test (Slot n)) (p : Bra (Slot n))

theorem delete_move (τ : Move n) (e : Even n) :
    ExteriorAlgebra.map τ.row (contractLeft (contactForm n u) p) =
      contractLeft (contactForm n (τ.row u)) (ExteriorAlgebra.map τ.row p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap,map_zero,AlgHom.commutes,contractLeft_algebraMap]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,ha,map_mul]
    rw [show ExteriorAlgebra.map τ.row (ι _ t) = ι _ (τ.row t)
      from ExteriorAlgebra.map_apply_ι τ.row t,contractLeft_ι_mul,contact_move _ _ e]

theorem wick_move (τ : Move n) (e : Even n) :
    ExteriorAlgebra.map τ.row (wick n z p) = wick n z (ExteriorAlgebra.map τ.row p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    change ExteriorAlgebra.map τ.row (wick n z (gen t * a)) =
      wick n z (ExteriorAlgebra.map τ.row (gen t * a))
    rw [wick_left,map_sub,map_mul,map_smul,delete_move _ _ τ e,ha,map_mul,
      show ExteriorAlgebra.map τ.row (gen t) = gen (τ.row t) from ExteriorAlgebra.map_apply_ι _ _,
      wick_left]

theorem delete_mirror (e : Even n) :
    (liftReverse (mirrorRow n)).action (contractLeft (contactForm n u) p) =
      -contractRight ((liftReverse (mirrorRow n)).action p) (contactForm n (mirrorRow n u)) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [contractLeft_algebraMap,map_zero,Algebra.algebraMap_eq_smul_one,map_smulₛₗ,AntiLift.one,
      map_smul,LinearMap.smul_apply,contractRight_one,smul_zero,neg_zero]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add,LinearMap.add_apply,neg_add]
  | ι_mul a t ha =>
    rw [contractLeft_ι_mul,map_sub,map_smulₛₗ,starRingEnd_apply,AntiLift.mul,AntiLift.mul,ha]
    have h : (liftReverse (mirrorRow n)).action (ι _ t) = ι _ (mirrorRow n t) :=
      (liftReverse _).letter t
    rw [h,contractRight_mul_ι,contact_mirror _ _ e,neg_smul,neg_mul]
    abel

theorem wick_mirror (e : Even n) :
    (liftReverse (mirrorRow n)).action (wick n z p) =
      wick n (star z) ((liftReverse (mirrorRow n)).action p) := by
  induction p using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,wick_one,map_smulₛₗ,
      AntiLift.one,RingHom.id_apply]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul a t ha =>
    change (liftReverse (mirrorRow n)).action (wick n z (gen t * a)) =
      wick n (star z) ((liftReverse (mirrorRow n)).action (gen t * a))
    rw [wick_left,map_sub,map_smulₛₗ,starRingEnd_apply,AntiLift.mul,AntiLift.mul,AntiLift.letter,
      delete_mirror _ _ e,ha,smul_neg,sub_neg_eq_add,wick_right]

theorem chart_move (τ : Move r.geometry.n) (P : SourcePolynomial r) :
    moveSource r τ (chart r z P) = chart r z (moveSource r τ P) :=
  funext fun U => wick_move _ _ τ r.geometry.even

theorem chart_reflected (P : SourcePolynomial r) :
    reflected r (chart r z P) = chart r (star z) (reflected r P) := by
  have h : mirrorSource r (chart r z P) = chart r (star z) (mirrorSource r P) :=
    funext fun _ => wick_mirror _ _ r.geometry.even
  rw [reflected,timeShift,h,chart_move]
  rfl

end XuGap.Su2Construction
end
