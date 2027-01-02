import RatioSupport.Site

/-! One majorant before any sum over positions. Its field-independent parameters can be used simultaneously throughout the admitted family. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}
variable (loc : I ↪ G) {S P : ℝ}

def envelope (cell : G → Site m) (loc : I ↪ G) (σ L P a b : ℝ) : RatioLabel G I → ℝ
  | .linear _ => L
  | .quadratic i j x l => P * actualRatioChain (decay (separation cell) (σ/2) a)
      (-decay (separation cell) (σ/2) b) (loc i) (loc j) (x::l)

theorem nn (hL : 0 ≤ L) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ q, 0 ≤ envelope cell loc σ L P a b q := by
  intro q
  cases q with
  | linear _ => exact hL
  | quadratic i j x l =>
    rw [envelope]
    exact mul_nonneg hP (RatioWords.nonneg (fun _ _ => mul_nonneg ha (Real.exp_nonneg _))
      (fun _ _ => mul_nonneg hb (Real.exp_nonneg _)) _ _ _)

def front (u L P a b S : ℝ) :=
  Real.exp u*L + 4*(Real.exp u*P)*((Real.exp u*b*S)*(Real.exp u*a*S))

theorem front_nn (hL : 0 ≤ L) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S) :
    0 ≤ front u L P a b S := by unfold front; positivity

theorem half (h : Real.exp u*b*S ≤ 1/2) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S) :
    Real.exp u * L + 2*(Real.exp u*P) *
      ((Real.exp u*b*S)/(1-Real.exp u*b*S) * (Real.exp u*a*S)) ≤ front u L P a b S := by
  have e : Real.exp u*b*S/(1-Real.exp u*b*S) ≤ 2*(Real.exp u*b*S) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ Real.exp u*b*S by positivity)]
  unfold front
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e
    (show 0 ≤ Real.exp u*a*S by positivity)) (show 0 ≤ 2*(Real.exp u*P) by positivity)).trans_eq ?_
  ring

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.envelope
#print axioms XuGap.RatioSupport.nn
#print axioms XuGap.RatioSupport.front
#print axioms XuGap.RatioSupport.front_nn
#print axioms XuGap.RatioSupport.half
