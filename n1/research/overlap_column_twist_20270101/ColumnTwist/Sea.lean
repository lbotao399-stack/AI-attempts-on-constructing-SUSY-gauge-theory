import ColumnTwist.Blade
import ColumnTwist.Rank

/-! Every exterior coefficient in the physical rank is invariant relative to the reference. This includes bare wedges of any basis and the zero-column overlap case. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace ColumnTwist

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
local notation "V" => Slot r.geometry.n

theorem sea (h : gaugeDensity r.beta U ≠ 0)
    (l : List (V → ℂ)) (hl : l.length = rank r U) :
    turn (blade occupation l) = blade occupation l := by
  rw [blade_character,hl,← same_phase (on_support r U h),← phase_number,phase_unit,one_smul]

def basisKet (B : Basis (Fin (rank r U)) ℂ
    (LinearMap.range (occupied r U).mulVecLin)) : Mat (State V) :=
  blade occupation (List.ofFn fun i => (B i).val)

theorem basis_turn (h : gaugeDensity r.beta U ≠ 0)
    (B : Basis (Fin (rank r U)) ℂ (LinearMap.range (occupied r U).mulVecLin)) :
    turn (basisKet r U B) = basisKet r U B := by
  apply sea r U h
  exact List.length_ofFn

theorem on_span (h : gaugeDensity r.beta U ≠ 0) {K : Mat (State V)}
    (hk : K ∈ Submodule.span ℂ (Set.range (basisKet r U) : Set (Mat (State V)))) : turn K = K := by
  induction hk using Submodule.span_induction with
  | mem _ hx => obtain ⟨B,rfl⟩ := hx; exact basis_turn r U h B
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add,a,b]
  | smul _ _ _ t => rw [map_smul,t]

def freeChoice : Mat (State V) :=
  basisKet r U (Module.finBasis ℂ (LinearMap.range (occupied r U).mulVecLin))

theorem direct (h : gaugeDensity r.beta U ≠ 0) :
    turn (freeChoice r U) = freeChoice r U := basis_turn r U h _

end ColumnTwist

#print axioms ColumnTwist.sea
#print axioms ColumnTwist.basis_turn
#print axioms ColumnTwist.on_span
#print axioms ColumnTwist.direct
