import ChargeLimit.CrossUndo
import ChargeLimit.CrossDelta

/-! Undoing the external Wick transformation leaves a single
deletion or a two-term reduction in the literal word. -/
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
namespace ChargeLimit.Cross
open Minor (Cover)
variable {N : ℕ+} {X Y : Grassmann N} {b c d f ρ : ℝ}

open Finite (MatrixZ letters mixed)
open MassBound (price row bill)
variable {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

open Center (undo convertRaw delta append removed extra ext slots)
variable {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

theorem undo_linear (D : FieldOp N) (i : Component N)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N) (U : GaugeField (N*2)) :
    undo N (Center.linearCross D i (ext Z l y U)) =
      ∑ q ∈ slots y, D i q • delta q (letters Z l y U) := by
  rw [Center.ext,Center.linear_restricted D i (Center.word Z l y U)]
  simp only [map_sum,map_smul,undo_delta,Center.inverse]

theorem undo_extra (D : FieldOp N) (i : Component N)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (y : Fin k → Lattice N) (U : GaugeField (N*2)) :
    undo N (extra D i (ext Z l y U)) =
      (∑ p ∈ slots y, ∑ q, D p q • reduction p q (letters Z l y U)) * gluino i := by
  rw [extra,undo_append,Center.ext,Center.restricted D (Center.word Z l y U)]
  change undo N (∑ p ∈ slots y, ∑ q, D p q • removed p q
    (convertRaw N (letters Z l y U))) * gluino i = _
  simp only [map_sum,map_smul,undo_removed]

def reduced (ρ d b : ℝ) := d*b*ρ + (1/2:ℝ)*(d^2*b)

lemma reduced_nonneg (hρ : 0 ≤ ρ) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    0 ≤ reduced ρ d b := by unfold reduced; positivity

theorem Jet.reduction (h : Jet ρ d X b) (p q : Component N) :
    Cover (Cross.reduction p q X) (reduced ρ d b) ρ := by
  have z := ((h.first p).mul (Minor.gluino_priced ρ q)).sub ((h.double p q).smul (1/2))
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num] at z
  exact z

end ChargeLimit.Cross
