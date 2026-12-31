import ChargeLimit.CrossMarked
import ChargeLimit.CrossSlot

/-! The spin response retains one inverse price from a deletion,
the linear bare coupling, and the ordinary overlap tail. -/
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

open Tail (ray ordinaryCost derivativeCost)
variable {m : ℕ}

def spinFactor (α : Fin 4) :=
  ∑ _a : Fin 3, ∑ s, gammaCost α s * ordinaryCost

lemma spinFactor_nonneg (α : Fin 4) : 0 ≤ spinFactor α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (gammaCost_nonneg _ _) Tail.ordinaryCost_pos.le

theorem spin (h : Jet ρ d (letters Z l y U) b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0) (hf : Far x y m) (α : Fin 4) :
    Cover (undo N (Center.spinCross β x α U (ext Z l y U)))
      (spinFactor α * |β| * ray m * (d*b)) ρ := by
  have hv := (wilsonFamily N β hc).regular U hu
  simp only [Center.spinCross,map_sum,map_smul,spinFactor,Finset.sum_mul]
  refine Cover.sum fun a => Cover.sum fun s => ?_
  refine ((linear h hb hd hv hf s a).smul (Center.slot β x α s a U)).mono ?_
  have ho := Tail.ordinaryCost_pos
  have hr := Tail.ray_pos m
  exact (mul_le_mul_of_nonneg_right (slot_bound hc hu x α s a) (by positivity)).trans
    (le_of_eq (by ring))

end ChargeLimit.Cross
