import Su2Thermal.Symmetry

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/MoveRow.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
namespace Torus.Move
variable {n : Shape} (τ : Torus.Move n)

def matrix : Op n := fun i j => if j = τ.slot i then τ.sgn i.1 else 0

def row : Test (Slot n) →ₗ[ℂ] Test (Slot n) := Matrix.vecMulLinear τ.matrix

theorem row_at (v : Test (Slot n)) (i : Slot n) :
    τ.row v (τ.slot i) = v i * τ.sgn i.1 := by
  change (v ᵥ* τ.matrix) (τ.slot i) = _
  simp only [Matrix.vecMul,dotProduct,matrix,Equiv.apply_eq_iff_eq,mul_ite,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem row_length (v : Test (Slot n)) : len (τ.row v) = len v := by
  have e : len (τ.row v) ^ 2 = len v ^ 2 := by
    rw [len_sq,len_sq,← Equiv.sum_comp τ.slot (fun i => ‖τ.row v i‖^2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [τ.row_at,norm_mul,mul_pow,sq ‖τ.sgn _‖,← norm_mul,τ.sgn_sq,norm_one,mul_one]
  nlinarith [len_nonneg v,len_nonneg (τ.row v)]

theorem continuous_cfg : Continuous τ.cfg :=
  continuous_pi fun l => continuous_apply (τ.site l.1,l.2)

theorem continuous_row : Continuous τ.row :=
  continuous_id.matrix_vecMul continuous_const

end Torus.Move
end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/MirrorRead.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}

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

theorem mirror_det (d : Fin 4) (U : Config n) (e : Even n.space) {β : ℝ}
    (ha : gaugeDensity β U ≠ 0) : (-mirT (n := n) d).det = 1 := by
  have h := mirror_source_factor d U ha 1 (fun i : Fin 0 => Fin.elim0 i)
  have he (V : Config n) (f : Fin 0 → Test (Slot n)) : fieldWord V 1 0 f = 1 :=
    (field_read V 1 f).symm.trans (by rw [blade_nil,field_empty,unit_mass_vacuum e])
  rw [he,he,star_one,one_mul] at h
  exact h.symm

theorem mirror_word (d : Fin 4) (U : Config n) (e : Even n.space) {β : ℝ}
    (ha : gaugeDensity β U ≠ 0) (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldWord (rcfg d U) m k (fun i => conjugateRow (-mirT d) (f i.rev)) =
      star (fieldWord U m k f) := by
  rw [mirror_source_factor d U ha,mirror_det d U e ha,mul_one]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/MoveRead.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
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

theorem det_one (U : Config n) (e : Even n.space) {β : ℝ} (ha : gaugeDensity β U ≠ 0) :
    τ.matrix.det = 1 := by
  have h := τ.source_factor U ha 1 (fun i : Fin 0 => Fin.elim0 i)
  have he (V : Config n) (f : Fin 0 → Test (Slot n)) : fieldWord V 1 0 f = 1 :=
    (field_read V 1 f).symm.trans (by rw [blade_nil,field_empty,unit_mass_vacuum e])
  rw [he,he,one_mul] at h
  exact h.symm

theorem field (U : Config n) (e : Even n.space) {β : ℝ} (ha : gaugeDensity β U ≠ 0)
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

theorem mirror_field (d : Fin 4) (U : Config n) (e : Even n.space) {β : ℝ}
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

end Thermal.Su2Construction
end
end
