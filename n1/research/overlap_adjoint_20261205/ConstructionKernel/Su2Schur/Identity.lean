import Su2Schur.Translation

/-! The two orders of integration agree on the full exterior algebra. No regularization of a singular coarse field is used. -/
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


variable [NeZero l] [NeZero n] (D : Op l) (J : Matrix (Slot n) (Slot l) ℂ)
  (hd : Dᵀ = -D)

def insertions : Bra (Slot l) →ₗ[ℂ] Bra (Slot n) :=
  source (inverse_skew (augmented_skew D J hd)) (response D J)

theorem full_source (e : Even n) (ha : IsUnit (augmented D J)) (q : Bra (Slot l))
    (p : Bra (Slot n)) :
    ordered D (pull J (1/3) p * q) =
      factor D J * ordered (reduced D J) (p * insertions D J hd q) := by
  revert p
  refine normal_induction (inverse_skew (augmented_skew D J hd)) (fun q => ∀ p,
    ordered D (pull J (1/3) p * q) =
      factor D J * ordered (reduced D J) (p * insertions D J hd q)) ?_ ?_ ?_ ?_ q
  · intro p
    rw [mul_one,insertions,source_one,mul_one]
    exact DFunLike.congr_fun (output D J e hd ha) p
  · intro a b h k p
    rw [mul_add,map_add,h,k,map_add,mul_add,map_add,mul_add]
  · intro z a h p
    rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  intro u a h p
  have hr := source_step D J hd ha u p a
  unfold joint at hr
  rw [mul_add,map_add,hr,insertions,map_add,source_rule,sub_add_cancel,
    show form (augmented D J)⁻¹ u = Occupied.pairing (u ᵥ* (augmented D J)⁻¹) from rfl,
    sub_add_cancel,← mul_assoc]
  exact h _

omit [NeZero n] [NeZero l] in
theorem source_pair {H : Op l} (hh : Hᵀ = -H) (M : Matrix (Slot l) (Slot n) ℂ)
    (u v : Test (Slot l)) :
    source hh M (gen u * gen v) =
      gen (u ᵥ* M) * gen (v ᵥ* M) - ((u ᵥ* H) ⬝ᵥ v) • (1 : Bra (Slot n)) := by
  have hv := source_rule hh M v 1
  rw [mul_one,source_one,mul_one,contractLeft_one,map_zero,sub_zero] at hv
  have he : contractLeft (form H u) (gen v) = ((u ᵥ* H) ⬝ᵥ v) • (1 : Bra (Slot l)) :=
    (contractLeft_ι _ _ _).trans (Algebra.algebraMap_eq_smul_one _)
  rw [source_rule,hv,he,map_smul,source_one]

end XuGap.Su2Construction.Schur
end
