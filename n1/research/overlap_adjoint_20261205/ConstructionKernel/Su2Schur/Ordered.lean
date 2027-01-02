import Su2Joint.RelativeKet
import Su2Block.Gaussian

/-! Berezin integration by parts for a general skew matrix in the original orientation, including the top and vacuum coefficients. -/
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


variable [NeZero n] (A : Op n)

/-- The Gaussian functional in the fixed slot order. The matrix may be singular. -/
def ordered : Ket (Slot n) :=
  ExteriorAlgebra.liftAlternating fun k =>
    (alternatingWord (orderedMatrix A) k).compLinearMap (slotMap n)

theorem on_word {k : ℕ} (f : Fin k → Test (Slot n)) :
    ordered A (blade f) =
      orderedWord (slotCount n) k (orderedMatrix A) (orderRows f) := by
  rw [ordered,blade,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  rfl

theorem on_unit :
    ordered A 1 = pfaffianOrdered (slotCount n) (orderedMatrix A) := by
  let f : Fin 0 → Test (Slot n) := fun i => i.elim0
  rw [← blade_nil f,on_word]
  unfold pfaffianOrdered
  congr 1
  funext i
  exact Fin.elim0 i

theorem on_top (B : Op n) (f : Fin (slotCount n) → Test (Slot n)) :
    ordered A (blade f) = ordered B (blade f) := by
  rw [on_word,on_word]
  apply saturated

omit [NeZero n] in
theorem skew_order (ha : Aᵀ = -A) : Skew (orderedMatrix A) := by
  intro i j
  exact congrArg (fun M => M ((slotOrder n).symm i) ((slotOrder n).symm j)) ha

theorem contact_equation (ha : Aᵀ = -A) {k : ℕ} (f : Fin k → Test (Slot n))
    (u z : Test (Slot n)) :
    ordered A (blade (extendTest f u (z ᵥ* A))) =
      (z ⬝ᵥ u) * ordered A (blade f) -
      ∑ j, (z ⬝ᵥ f j) * ordered A (blade (Function.update f j u)) := by
  have h := contact_all _ (orderRows f) (skew_order A ha) (orderRow u) (orderRow z)
  rw [← ordered_vec,← ordered_extend,ordered_dot] at h
  simp only [← ordered_update] at h
  have d (j : Fin k) : orderRow z ⬝ᵥ orderRows f j = z ⬝ᵥ f j := ordered_dot _ _
  simp only [on_word,d] at h ⊢
  exact h

theorem contract (ha : Aᵀ = -A) (z : Test (Slot n)) (a : Bra (Slot n)) :
    ordered A (raw (z ᵥ* A) a) = ordered A (remove z a) := by
  suffices (ordered A).comp (raw (z ᵥ* A)) =
      (ordered A).comp (remove z) from DFunLike.congr_fun this a
  apply blade_ext
  intro k f
  simp only [LinearMap.comp_apply]
  cases k with
  | zero =>
    rw [blade_nil,remove_empty,map_zero]
    let g : Fin 0 → Test (Slot n) := fun j => j.elim0
    rw [← blade_nil g,raw_apply,← blade_snoc,on_word]
    have h := slot_even n
    rw [Nat.even_iff] at h
    exact word_empty_degree _ _ (by omega)
  | succ k =>
    obtain ⟨g,u,rfl⟩ : ∃ (g : Fin k → Test (Slot n)) (u : Test (Slot n)), f = Fin.snoc g u :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    rw [exterior_contact,raw_apply,blade_snoc,← Occupied.blade_append,map_sub,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact contact_equation A ha g u z

theorem integrate_by_parts (ha : Aᵀ = -A) (z : Test (Slot n)) (p : Bra (Slot n)) :
    ordered A (gen (z ᵥ* A) * p) = -ordered A (contractLeft (Occupied.pairing z) p) := by
  have he := contract A ha z (involute p)
  rw [raw_apply,last_letter,involute_involute] at he
  have hd := delete_right (involute p) (Occupied.pairing z)
  rw [involute_involute] at hd
  rw [he,hd,map_neg,neg_neg]
  rfl

theorem berezin_equation (ha : Aᵀ = -A) : equation A (ordered A) := by
  intro i p
  simpa only [Matrix.single_vecMul,one_smul,coordinate_pairing] using
    integrate_by_parts A ha (Pi.single i 1) p

end XuGap.Su2Construction.Schur
end
