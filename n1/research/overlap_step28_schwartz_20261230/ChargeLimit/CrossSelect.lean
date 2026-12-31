import ChargeLimit.CrossRaw
import ChargeLimit.CenterCharged

/-! Integrability and estimate pass to the selected row at the weighted
integrand, with no absolute-value cost for either axial projection. -/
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

open Center (Valid read coefficient product selectPart odd)
open Equation (Mark)
open Contact (weighted)
open Finite (partition partition_ne)

structure Small (β : ℝ) (κ : SU2 → ℝ) (A : Mark N) (b : ℝ) : Prop where
  valid : Valid β κ A
  bound : ‖read β κ A‖ ≤ b

lemma weight (A : Mark N) (β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) :
    coefficient β κ U (A U) = partition N * weighted β κ (fun V => undo N (A V)) U := by
  rw [Center.coefficient,LinearMap.smul_apply,smul_eq_mul,Contact.average_fiber,
    ← Contact.wick_one,weighted,mul_left_comm]

theorem project {B : Mark N} (h : Small β κ (product (ext Z l y) B) b)
    (hw : Finite.IndexWindow N κ) (he : ∀ j, Finite.EigenRow Z (l j))
    (hy : Function.Injective y) (ho : ∀ U, odd (B U)) (u : Bool) :
    Small β κ (product (ext Z l y) (selectPart u B)) b := by
  have e : weighted β κ (fun U => undo N (product (ext Z l y) (selectPart u B) U)) =
      if Center.active l u then weighted β κ (fun U => undo N (product (ext Z l y) B U))
      else 0 := by
    funext U
    apply mul_left_cancel₀ (partition_ne N)
    rw [← weight]
    unfold product selectPart
    rw [Center.select hw β (Center.definite he hy U) (ho U)]
    unfold Center.active
    by_cases ha : (∏ j, Finite.phase (l j)) * Center.phase u = 1
    · rw [if_pos ha,if_pos ha]
      exact weight (product (ext Z l y) B) β κ U
    rw [if_neg ha,if_neg ha,Pi.zero_apply,mul_zero]
  refine ⟨?_,?_⟩
  · unfold Valid LatticeWard.Readable
    rw [e]
    split
    · exact h.valid
    exact MeasureTheory.integrable_zero _ _ _
  rw [Center.read_select hw β he hy u ho]
  split
  · exact h.bound
  rw [norm_zero]
  exact (norm_nonneg _).trans h.bound

end ChargeLimit.Cross
