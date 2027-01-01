import LevelFlow.Pure

/-! The reference change on the original labels and the native coefficient list. The lift used for the final letters may differ from the initial one. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ}

structure Chart (d : ℕ) where
  initial : Start d
  route : List (Layer Field d)
  reference : ℂ
  ref_ne : reference ≠ 0
  stamp : Label →ₗ[ℂ] Raw
  unit : ℂ

variable (C : Chart d)

def Chart.good : Prop :=
  C.initial.regular ∧ Aligned C.route quarter ∧ WeightTurn.Lift C.stamp

def Chart.change : Module.End ℂ (Rows Field Unit d) :=
  (atReference C.route C.reference Unit).comp (C.initial.E C.unit)

def Chart.coefficients : Label →ₗ[ℂ] Rows Field Unit d :=
  C.change.comp (anchor d)

def Chart.column : Label →ₗ[ℂ] Native :=
  (emit C.stamp d).comp C.coefficients

theorem Chart.correct (x : Rows Field Unit d) (W : List (Layer Field d)) :
    C.reference ^ 4 • flowing (C.route ++ W) Unit (C.change x) =
      flowing W Unit (C.initial.E C.unit x) :=
  same_start C.route W C.ref_ne _

theorem Chart.turn (h : C.good) (x : Rows Field Unit d) :
    C.change (action quarter Unit d x) = action quarter Unit d (C.change x) := by
  rw [Chart.change,LinearMap.comp_apply,LinearMap.comp_apply,C.initial.E_turn h.1,h.2.1.reference]

theorem Chart.native (h : C.good) (v : Label) (γ : List (Fin 4)) :
    rawQuarter (C.column v γ) = C.column (lQuarter v) γ := by
  change rawQuarter (emit C.stamp d (C.change (anchor d v)) γ) =
    emit C.stamp d (C.change (anchor d (lQuarter v))) γ
  rw [anchor_turn,C.turn h,emit_turn h.2.2]

theorem Chart.filtered (h : C.good) {n : ℕ} {v : Label} (e : v ∈ Label.dim n)
    (γ : List (Fin 4)) :
    C.column v γ ∈ LatticeGap.polyDim (n - 2 * γ.length) :=
  emit_degree h.2.2 ((C.initial.E_supported C.unit (anchor_small e)).reference C.route C.reference) γ

end LevelFlow

#print axioms LevelFlow.Chart.correct
#print axioms LevelFlow.Chart.turn
#print axioms LevelFlow.Chart.native
#print axioms LevelFlow.Chart.filtered
