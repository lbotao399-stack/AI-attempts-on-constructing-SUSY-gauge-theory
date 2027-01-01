import ChargeLimit.IntegratedTurn

/-! Four-color cancellation for each derivative, including the positive right derivative. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Equation (spot)
open Adapter (legacy)
open Tree (pulse)
variable {g : Fields N → ℝ} (r : Bool) (e : Edge N) (a : Fin 3)

lemma rotate_legacy (s : SU2) (U : GaugeField (N*2)) (t : ℝ) :
    point (rotate s⁻¹ (legacy r e a t (rotate s U))) =
      side r (turned s (pulsePath r e a t)) (point U) := by
  rw [legacy_mul]
  have h : rotate s⁻¹ (if r then rotate s U * legacy r e a t 1
      else legacy r e a t 1 * rotate s U) =
      if r then U * rotate s⁻¹ (legacy r e a t 1) else rotate s⁻¹ (legacy r e a t 1) * U := by
    funext l
    cases r <;> simp only [Bool.false_eq_true,↓reduceIte,rotate,gaugeTransform,Pi.mul_apply,inv_inv] <;>
      group
  rw [h]
  cases r <;> funext l <;>
    simp only [Bool.false_eq_true,↓reduceIte,point,side,Pi.mul_apply,turned,inward,pulsePath,
      rotate,gaugeTransform,inv_inv] <;> rfl

lemma turn_pulse (s : SU2) :
    HasDerivAt (fun t => turned s (pulsePath r e a t)) (turned s (pulseMatrix r e a)) 0 := by
  refine hasDerivAt_pi.mpr (fun i => ?_)
  exact (((hasDerivAt_pi.mp (pulse_velocity r e a)) i).const_mul (s⁻¹).val).mul_const s.val

lemma rotated_strike (hg : ContDiff ℝ 2 g) (hi : Invariant g) (s : SU2) (F : Space N) :
    strike r e a g (base (twist s F)) =
      fderiv ℝ g (base F) (side r (turned s (pulseMatrix r e a)) (base F)) := by
  have h := side_deriv r (base F) (turn_pulse r e a s)
  have he := (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ h
  have h0 : turned s (pulsePath r e a 0) = 1 := by
    rw [pulse_zero]
    funext i
    change (s⁻¹).val * 1 * s.val = 1
    rw [mul_one]
    exact congrArg Subtype.val (inv_mul_cancel s)
  simp only [h0,side_one,Function.comp_def] at he
  rw [base,base_twist]
  apply (strike_deriv r e a hg _).unique
  have eq (t : ℝ) : g (point (legacy r e a t (rotate s (fill 1 F)))) =
      g (side r (turned s (pulsePath r e a t)) (base F)) := by
    rw [← hi s⁻¹,rotate_legacy]
    rfl
  simp only [eq]
  exact he

theorem strike_balance (hg : ContDiff ℝ 2 g) (hi : Invariant g) :
    Balanced (strike r e a g) := by
  intro F
  simp only [rotated_strike r e a hg hi,← map_add]
  cases r <;> simp only [side,Bool.false_eq_true,↓reduceIte,← add_mul,← mul_add,
    pulseMatrix,cancel,zero_mul,mul_zero,map_zero]

end Model

end ChargeLimit.Thermal
