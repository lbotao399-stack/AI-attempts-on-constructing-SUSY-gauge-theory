import ChargeLimit.CrossMarked
import ChargeLimit.CrossColor

/-! Both directed contributions admit the same estimate. Their signed
half sum keeps this bound without doubling it. -/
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

def linkFactor (α : Fin 4) :=
  ∑ j, ∑ a, ∑ s, ‖gamma j α s‖ * derivativeCost a

lemma linkFactor_nonneg (α : Fin 4) : 0 ≤ linkFactor α :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (Tail.derivativeCost_nonneg _)

theorem directed (h : Jet ρ d (letters Z l y U) b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hρ : 0 ≤ ρ) {w : Weight N} (hu : w.density U ≠ 0) (hf : Far x y m)
    (r : Bool) (α : Fin 4) :
    Cover (undo N (Center.directedCross r x α U (ext Z l y U)))
      (linkFactor α * ray m * reduced ρ d b * ρ) ρ := by
  simp only [Center.directedCross,Center.fieldCross,map_sum,map_smul,linkFactor,
    Finset.sum_mul,mul_assoc]
  refine Cover.sum fun j => Cover.sum fun a => ?_
  have v := (Cover.sum fun s =>
    (marked h hb hd hρ hu hf r j a (x,s,a)).smul (gamma j α s)).smul (Clover.ori r)
  simp only [ori_norm,one_mul,mul_assoc] at v
  exact v

theorem link (h : Jet ρ d (letters Z l y U) b) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hρ : 0 ≤ ρ) {w : Weight N} (hu : w.density U ≠ 0) (hf : Far x y m) (α : Fin 4) :
    Cover (undo N (Center.linkCross x α U (ext Z l y U)))
      (linkFactor α * ray m * reduced ρ d b * ρ) ρ := by
  rw [Center.linkCross,map_smul,map_add]
  have v := ((directed h hb hd hρ hu hf false α).add
    (directed h hb hd hρ hu hf true α)).smul (1/2)
  exact v.mono (le_of_eq (by rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num]; ring))

end ChargeLimit.Cross
