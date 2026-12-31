import ChargeLimit.CrossPrice
import ChargeLimit.CenterDeletion

/-! Integrate with the literal Wilson weight and divide by the original
massless vacuum. The two bounds also hold at zero separation for the cross terms. -/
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

open Center (read linkCross spinCross)

theorem normalized_link (Z : MatrixZ) (l : Fin k → Paper.Field) (β : ℝ) (hc : IsCutoff κ)
    (hf : Far x y m) (ht : t ∈ Set.Ioc (0:ℝ) 1) (α : Fin 4) :
    ‖read β κ (fun U => linkCross x α U (ext Z l y U))‖ ≤
      linkCost α k t * loss N β κ Z l t m := by
  have hp := (inv_pos.mpr ht.1).le
  have h := fun (U : GaugeField (N*2)) (hu : wilsonWeight β κ U ≠ 0) =>
    link (words ht.1 hc hu Z l y) (MassBound.bill_nonneg hp Z l) (hit_nonneg k ht.1) hp
      (w:=wilsonFamily N β hc) hu hf α
  refine (MassBound.normalized hc ht.1 ht.2 h).trans (le_of_eq ?_)
  rw [mul_assoc (linkFactor α * ray m),reduce_price k _ ht.1,linkCost,loss,MassBound.offer]
  ring

theorem normalized_spin (Z : MatrixZ) (l : Fin k → Paper.Field) (β : ℝ) (hc : IsCutoff κ)
    (hf : Far x y m) (ht : t ∈ Set.Ioc (0:ℝ) 1) (α : Fin 4) :
    ‖read β κ (fun U => spinCross β x α U (ext Z l y U))‖ ≤
      spinCost α k β t * loss N β κ Z l t m := by
  have hp := (inv_pos.mpr ht.1).le
  have h := fun (U : GaugeField (N*2)) (hu : wilsonWeight β κ U ≠ 0) =>
    spin (words ht.1 hc hu Z l y) (MassBound.bill_nonneg hp Z l) (hit_nonneg k ht.1) hc hu hf α
  refine (MassBound.normalized hc ht.1 ht.2 h).trans (le_of_eq ?_)
  unfold spinCost loss hit MassBound.offer
  ring

end ChargeLimit.Cross
