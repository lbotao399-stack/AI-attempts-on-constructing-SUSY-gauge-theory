import Su2Construction.TorusOperator
import Su2Construction.TorusReversal

/-! The sign of the signed site permutation is fixed by the
antiperiodic lift of the reflected coordinate. Both sides of the
congruence contain this sign. Calibrate the determinant at mass one. -/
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

def conjugateRow (A : Op n) : Test (Slot n) →ₛₗ[starRingEnd ℂ] Test (Slot n) where
  toFun f := (fun i => star (f i)) ᵥ* A
  map_add' f g := by
    change (fun i => star (f i + g i)) ᵥ* A = _
    simp only [star_add]
    exact Matrix.add_vecMul _ _ _
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,star_mul',starRingEnd_apply]
    funext i
    simp only [Matrix.vecMul,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem mirror_source_factor (d : Fin 4) (U : Config n) {β : ℝ}
    (ha : gaugeDensity β U ≠ 0) (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldWord (rcfg d U) m k (fun i => conjugateRow (-mirT d) (f i.rev)) =
      star (fieldWord U m k f) * (-mirT (n := n) d).det := by
  let A := (majoranaMatrix U m).map star
  let T := -mirT (n := n) d
  have hs : Skew (orderedMatrix A) := by
    intro j i
    change star (orderedMatrix (majoranaMatrix U m) i j) =
      -star (orderedMatrix (majoranaMatrix U m) j i)
    rw [skew_majorana β U m ha,star_neg]
  have he : majoranaMatrix (rcfg d U) m = -(Tᵀ * A * T) := by
    rw [majorana_rcfg]
    unfold T A
    rw [Matrix.transpose_neg,neg_mul,neg_mul_neg]
  have hc := source_congruence A T hs (fun j l => star (f j l))
  have hN : slotCount n % 4 = 0 := by unfold slotCount; omega
  have hr := orderedWord_rev hN (orderedMatrix (-(Tᵀ * A * T)))
    (orderRows fun j => conjugateRow T (f j))
  rw [show -orderedMatrix (-(Tᵀ * A * T)) = orderedMatrix (Tᵀ * A * T) by
    ext i j; exact neg_neg _] at hr
  rw [fieldWord,he,fieldWord,orderedWord_star]
  exact hr.trans hc

theorem mirror_det (d : Fin 4) (U : Config n) (e : Even n) {β : ℝ}
    (ha : gaugeDensity β U ≠ 0) : (-mirT (n := n) d).det = 1 := by
  have h := mirror_source_factor d U ha 1 (fun i : Fin 0 => Fin.elim0 i)
  have he (V : Config n) (f : Fin 0 → Test (Slot n)) : fieldWord V 1 0 f = 1 :=
    (field_read V 1 f).symm.trans (by rw [blade_nil,field_empty,unit_mass_vacuum e])
  rw [he,he,star_one,one_mul] at h
  exact h.symm

theorem mirror_word (d : Fin 4) (U : Config n) (e : Even n) {β : ℝ}
    (ha : gaugeDensity β U ≠ 0) (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldWord (rcfg d U) m k (fun i => conjugateRow (-mirT d) (f i.rev)) =
      star (fieldWord U m k f) := by
  rw [mirror_source_factor d U ha,mirror_det d U e ha,mul_one]

end XuGap.Su2Construction
end
