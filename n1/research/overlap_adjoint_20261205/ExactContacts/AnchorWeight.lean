import ExactContacts.HoldSlope

/-!
# A positive calibrated source weight at one coupling defines all real tilts
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {F : Config n → ℝ} {B : ℝ}

def moved (P : Bool) (β : ℝ) (F : Config n → ℝ) (y : ℝ) (U : Config n) :=
  Real.exp ((y-β)*(6*(n:ℝ)^4 - deficit P U)) * F U

theorem moved_at (P : Bool) (β : ℝ) (F : Config n → ℝ) : moved P β F β = F := by
  ext U
  simp [moved]

theorem moved_continuous (P : Bool) (β y : ℝ) (k : Continuous F) :
    Continuous (moved P β F y) :=
  (continuous_const.mul (continuous_const.sub (deficit_continuous P))).rexp.mul k

theorem moved_shift (P : Bool) (β y t : ℝ) (F : Config n → ℝ) (U : Config n) :
    Real.exp (t * deficit P U) * moved P β F y U =
      Real.exp t^(6*n^4) * moved P β F (y-t) U := by
  rw [moved,moved,←mul_assoc,←mul_assoc,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
  push_cast
  ring_nf

def anchored (P : Bool) (β : ℝ) (F : Config n → ℝ) (k : Continuous F) (u : ∀ U, 0 ≤ F U)
    (a : 0 < ∫ U, F U ∂linkMeasure n) : TiltLaw n P where
  W := moved P β F
  cont := fun y => moved_continuous _ _ y k
  nn := fun _ U => mul_nonneg (Real.exp_pos _).le (u U)
  tilt := fun y t U => moved_shift _ _ y t F U
  positive := by
    intro y _
    have s : Function.support (moved P β F y) = Function.support F := by
      ext U
      simp [Function.mem_support,moved,Real.exp_ne_zero]
    rw [integral_pos_iff_support_of_nonneg (f:=moved P β F y) (fun U => mul_nonneg (Real.exp_pos _).le (u U))
      ((moved_continuous P β y k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),s]
    exact (integral_pos_iff_support_of_nonneg u
      (k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp a

theorem anchor_eq (P : Bool) (β : ℝ) (k : Continuous F) (u : ∀ U, 0 ≤ F U)
    (a : 0 < ∫ U, F U ∂linkMeasure n) : (anchored P β F k u a).W β = F := moved_at _ _ _

end TiltLaw

end ExactContacts.Curvature
