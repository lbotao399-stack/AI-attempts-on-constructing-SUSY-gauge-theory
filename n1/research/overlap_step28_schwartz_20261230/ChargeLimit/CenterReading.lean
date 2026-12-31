import ChargeLimit.CenterAdmitted

/-! The centered law is exactly the auxiliary block Berezin integral
with its own vacuum. Both vacua are integrated before division. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open MeasureTheory Finite

def read (β : ℝ) (c : SU2 → ℝ) (Y : Mark N) :=
  expectation β c fun U => undo N (Y U)

def aux (β : ℝ) (c : SU2 → ℝ) (Y : Mark N) :=
  ∫ U, (wilsonWeight β c U : ℂ) *
    fiber (opposite N) (fermionLinks U) (Y U) ∂gaugeMeasure (N*2)

lemma point (cut : Lattice N) (V : GaugeField N) (A : Grassmann N) :
    fiber cut V (convertRaw N A) =
      partition N * berezin (gaussian (C N * overlap cut V) * A) := by
  rw [Contact.average_fiber,← Contact.wick_one,inverse]

lemma aux_eq (β : ℝ) (c : SU2 → ℝ) (Y : Mark N) :
    aux β c Y = partition N * latticeIntegral β c (fun U => undo N (Y U)) := by
  rw [aux,latticeIntegral,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  dsimp only
  rw [Contact.average_fiber,← Contact.wick_one,mul_left_comm]
  rfl

lemma aux_vacuum (β : ℝ) (c : SU2 → ℝ) :
    aux (N:=N) β c (fun _ => 1) =
      partition N * latticeIntegral (N:=N) β c (fun _ => 1) := by
  simp only [aux_eq,undo,Contact.wick_unit]

theorem nonzero (β : ℝ) (hc : IsCutoff c) : aux (N:=N) β c (fun _ => 1) ≠ 0 := by
  rw [aux_vacuum]
  exact mul_ne_zero (partition_ne N) (denominator_ne _ hc)

theorem ratio (β : ℝ) (c : SU2 → ℝ) (Y : Mark N) :
    read β c Y = aux β c Y / aux (N:=N) β c (fun _ => 1) := by
  rw [aux_vacuum,aux_eq,mul_div_mul_left _ _ (partition_ne N)]
  rfl

theorem literal (β : ℝ) (c : SU2 → ℝ) (Y : Mark N) :
    read β c (fun U => convertRaw N (Y U)) = expectation β c Y := by
  simp only [read,inverse]

end ChargeLimit.Center
