import Su2Thermal.Vacuum

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/PhysicalContact.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
variable {n : Shape} {k : ℕ}

def orderRow (u : Slot n → ℂ) : Row (slotCount n) := fun i => u ((slotOrder n).symm i)

def orderRows (f : Fin k → Slot n → ℂ) : Rows (slotCount n) k :=
  fun j => orderRow (f j)

def extendTest (f : Fin k → Slot n → ℂ) (u v : Slot n → ℂ) : Fin (k+2) → Slot n → ℂ :=
  Fin.addCases f ![u,v]

theorem ordered_extend (f : Fin k → Slot n → ℂ) (u v : Slot n → ℂ) :
    orderRows (extendTest f u v) = appendRows (orderRows f) (orderRow u) (orderRow v) := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro i
    simp [orderRows,extendTest,append_left]
  · intro i
    rw [append_right]
    fin_cases i <;> simp [orderRows,extendTest]

theorem ordered_update (f : Fin k → Slot n → ℂ) (u : Slot n → ℂ) (j : Fin k) :
    orderRows (Function.update f j u) = Function.update (orderRows f) j (orderRow u) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [orderRows]
  · simp [orderRows,h]

theorem ordered_dot (z u : Slot n → ℂ) : orderRow z ⬝ᵥ orderRow u = z ⬝ᵥ u :=
  Equiv.sum_comp (slotOrder n).symm (fun i => z i * u i)

theorem ordered_vec (z : Slot n → ℂ) (M : Op n) :
    orderRow (z ᵥ* M) = orderRow z ᵥ* orderedMatrix M := by
  funext j
  exact (Equiv.sum_comp (slotOrder n).symm (fun i => z i * M i ((slotOrder n).symm j))).symm

attribute [local instance] slot_nonzero

theorem field_contact (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0)
    (f : Fin k → Slot n → ℂ) (u z : Slot n → ℂ) :
    fieldWord U m (k+2) (extendTest f u (z ᵥ* majoranaMatrix U m)) =
      (z ⬝ᵥ u) * fieldWord U m k f -
      ∑ j, (z ⬝ᵥ f j) * fieldWord U m k (Function.update f j u) := by
  have h := contact_all _ (orderRows f) (skew_majorana β U m ha) (orderRow u) (orderRow z)
  rw [← ordered_vec,← ordered_extend,ordered_dot] at h
  simp only [← ordered_update] at h
  have d (j : Fin k) : orderRow z ⬝ᵥ orderRows f j = z ⬝ᵥ f j := ordered_dot _ _
  simp only [d] at h
  exact h

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/PhysicalCongruence.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
variable {n : Shape} {k : ℕ}

theorem order_mul (M B : Op n) :
    orderedMatrix (M * B) = orderedMatrix M * orderedMatrix B := by
  ext i j
  exact (Equiv.sum_comp (slotOrder n).symm
    (fun a => M ((slotOrder n).symm i) a * B a ((slotOrder n).symm j))).symm

theorem order_transpose (M : Op n) : orderedMatrix Mᵀ = (orderedMatrix M)ᵀ := rfl

theorem order_det (M : Op n) : (orderedMatrix M).det = M.det :=
  Matrix.det_reindex_self (slotOrder n) M

theorem change_ordered (T : Op n) (f : Fin k → Slot n → ℂ) :
    orderRows (fun j => f j ᵥ* T) = changeRows (orderedMatrix T) (orderRows f) :=
  funext (fun j => ordered_vec (f j) T)

attribute [local instance] slot_nonzero

theorem source_congruence (M T : Op n) (s : Skew (orderedMatrix M))
    (f : Fin k → Slot n → ℂ) :
    orderedWord (slotCount n) k (orderedMatrix (Tᵀ * M * T))
        (orderRows (fun j => f j ᵥ* T)) =
      orderedWord (slotCount n) k (orderedMatrix M) (orderRows f) * T.det := by
  rw [order_mul,order_mul,order_transpose,change_ordered,word_congruence _ _ s,order_det]

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/PhysicalDomain.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Thermal.ActualMicroscopicRowsU01
variable (r : Thermal.ActualU1FiniteRegulator)

abbrev SourceRow (r : Thermal.ActualU1FiniteRegulator) := r.gaugeConfig → r.slots → ℂ

end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/SourceDomain.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open MeasureTheory Thermal.ActualU1AdmittedPolarityU01 Thermal.ActualU1SourceWellDefinedU01
variable (r : Thermal.ActualU1FiniteRegulator)

def Covered {Y : Type} [TopologicalSpace Y] (f : r.gaugeConfig → Y) :=
  ∃ F : r.gaugeConfig → Y, Continuous F ∧
    ∀ U, gaugeDensity r.beta U ≠ 0 → f U = F U

variable (u g : r.gaugeConfig → r.slots → ℂ)
end Thermal.OriginalMeasure
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_occupied_20261228/SourceExterior.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure.Occupied
open ExteriorAlgebra
variable {I : Type} {k : ℕ}
variable {n : Shape}
attribute [local instance] slot_nonzero

def slotMap (n : Shape) : Test (Slot n) →ₗ[ℂ] Row (slotCount n) where
  toFun := orderRow
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fieldKet (U : Config n) (m : ℝ) : Ket (Slot n) :=
  liftAlternating (fun d =>
    (alternatingWord (orderedMatrix (majoranaMatrix U m)) d).compLinearMap (slotMap n))

theorem field_read (U : Config n) (m : ℝ) (f : Fin k → Test (Slot n)) :
    fieldKet U m (blade f) = fieldWord U m k f := by
  rw [fieldKet,blade,liftAlternating_apply_ιMulti]
  rfl

theorem field_empty (U : Config n) (m : ℝ) :
    fieldKet U m 1 = vacuum U m := by
  let f : Fin 0 → Test (Slot n) := fun j => Fin.elim0 j
  rw [← blade_nil f,field_read]
  exact fieldWord_empty _ _

end Thermal.OriginalMeasure.Occupied
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_occupied_20261228/ExteriorEquation.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure.Occupied
open Function
variable {n : Shape} {β m : ℝ} {U : Config n}

theorem field_odd {k : ℕ} (h : Odd k) (f : Fin k → Test (Slot n)) :
    fieldWord U m k f = 0 := by
  have hn := slot_even n
  rw [Nat.even_iff] at hn
  rw [Nat.odd_iff] at h
  letI := slot_nonzero n
  exact word_empty_degree _ _ (by omega)

end Thermal.OriginalMeasure.Occupied
end
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_finite_measure_20261228/EquationUnits.lean at 7b56eecdf. -/
section
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset Thermal.ActualFiniteSU2OverlapU01
namespace Thermal.OriginalMeasure
open Thermal.ActualU1WilsonFrameU01

theorem charge_inverse {n : Shape} : -charge * charge (n := n) = 1 := by
  rw [neg_mul,charge,liftSpin_mul,charge_sq,liftSpin_neg,liftSpin_one,neg_neg]

variable (r : Thermal.ActualU1FiniteRegulator)

theorem smeared_vector (f : r.slots → ℂ) :
    r.physicalFieldRow f = ((r.spacing^2 * Real.sqrt r.spacing:ℝ):ℂ) • f := rfl

end Thermal.OriginalMeasure
end
end
