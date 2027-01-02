import Su2Construction.MoveRow
import Su2Construction.WordLift
import Su2Construction.MirrorRead
import Su2Construction.TorusMeasure

/-! The same vacuum calibration works for translations. The pullback
of a source translates all gauge arguments and every fermion slot. -/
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

namespace Torus.Move
variable (τ : Torus.Move n)

theorem transpose_left (A : Op n) (i j : Slot n) :
    (τ.matrixᵀ * A : Op n) (τ.slot i) j = τ.sgn i.1 * A i j := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,matrix,Equiv.apply_eq_iff_eq,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem matrix_change (U : Config n) (m : ℝ) :
    τ.matrixᵀ * majoranaMatrix (τ.cfg U) m * τ.matrix = majoranaMatrix U m := by
  ext i j
  obtain ⟨i,rfl⟩ := τ.slot.surjective i
  obtain ⟨j,rfl⟩ := τ.slot.surjective j
  rw [τ.majorana_slot,Matrix.mul_apply]
  simp only [τ.transpose_left,matrix,Equiv.apply_eq_iff_eq,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

theorem source_factor (U : Config n) {β : ℝ} (ha : gaugeDensity β U ≠ 0)
    (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldWord U m k (fun j => τ.row (f j)) = fieldWord (τ.cfg U) m k f * τ.matrix.det := by
  have h := source_congruence (majoranaMatrix (τ.cfg U) m) τ.matrix
    (skew_majorana β _ m (by rw [τ.density_cfg]; exact ha)) f
  rw [matrix_change] at h
  exact h

theorem det_one (U : Config n) (e : Even n) {β : ℝ} (ha : gaugeDensity β U ≠ 0) :
    τ.matrix.det = 1 := by
  have h := τ.source_factor U ha 1 (fun i : Fin 0 => Fin.elim0 i)
  have he (V : Config n) (f : Fin 0 → Test (Slot n)) : fieldWord V 1 0 f = 1 :=
    (field_read V 1 f).symm.trans (by rw [blade_nil,field_empty,unit_mass_vacuum e])
  rw [he,he,one_mul] at h
  exact h.symm

theorem field (U : Config n) (e : Even n) {β : ℝ} (ha : gaugeDensity β U ≠ 0)
    (m : ℝ) (p : Bra (Slot n)) :
    fieldKet U m (ExteriorAlgebra.map τ.row p) = fieldKet (τ.cfg U) m p := by
  refine blade_span p (fun x => fieldKet U m (ExteriorAlgebra.map τ.row x) =
    fieldKet (τ.cfg U) m x) ?_ ?_ ?_
  · intro k f
    rw [lift_blade,field_read,field_read,τ.source_factor U ha,τ.det_one U e ha,mul_one]
  · intro z x hx
    rw [map_smul,map_smul,map_smul,hx]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy]

end Torus.Move

theorem mirror_field (d : Fin 4) (U : Config n) (e : Even n) {β : ℝ}
    (ha : gaugeDensity β U ≠ 0) (m : ℝ) (p : Bra (Slot n)) :
    fieldKet U m ((liftReverse (conjugateRow (-mirT d))).action p) =
      star (fieldKet (rcfg d U) m p) := by
  refine blade_span p (fun x => fieldKet U m ((liftReverse (conjugateRow (-mirT d))).action x)
    = star (fieldKet (rcfg d U) m x)) ?_ ?_ ?_
  · intro k f
    rw [lift_reverse_blade,field_read,field_read]
    have h := mirror_word d (rcfg d U) e (β := β) (by rw [density_rcfg]; exact ha) m f
    rwa [rcfg_rcfg] at h
  · intro z x hx
    rw [map_smulₛₗ,map_smul,map_smul,hx,smul_eq_mul,smul_eq_mul,star_mul',starRingEnd_apply]
  · intro x y hx hy
    rw [map_add,map_add,map_add,star_add,hx,hy]

end XuGap.Su2Construction
end
