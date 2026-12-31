import SourceWeights.Displacement

/-! After moving direction weights there is still an exponential bound in the anchor distance. Start with the sum of absolute lifted coefficients at three times the final exponent. -/
namespace XuGap.SourceWeights
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open LocalRows (tau Jet)
open PatchGap (rot adj coord)
open TreeSlice (travel)
open FrozenLog (angular)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N P : ℕ} {x : E} {t D A B W α ρ : ℝ} {f g : E → ℝ}
    {m n l : ℕ} [NeZero m] [NeZero n] [NeZero l] {u v : E → SU2}
    {U : E → Config n} {z : Site n} {p : List Step}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open AxialCopies (center cell copied)
open HeldChart (left)
open LocalRows (tau_nn tau_move)
variable {L : Link m → E →L[ℝ] (Fin 3 → ℝ)} {V : Config m}
    {o : ActualNativeFaceSelectorBall851.Site m} (hw : 0 ≤ W) (le : ∀ e, ‖L e‖ ≤ W*tau P o e.1)

variable {loc : Site n → Site m} (proj : Projects loc) (vel : Carries N x t D P o loc U)
    {y : Site m} {r : ℕ}

open WindowJets (marked)
open WickJets (priced)
variable {a : Lift n} {cut : ℕ} {b : Site m} (hρ : 0 < ρ)

def charge (N P : ℕ) (ρ : ℝ) := cost N P ρ * moment ρ (P*N)

include hρ in
theorem charge_nn (N P : ℕ) : 0 ≤ charge N P ρ :=
  mul_nonneg (cost_nn hρ N P) (moment_nn hρ _)

def weight (N P : ℕ) (ρ : ℝ) (y b : Site m) (p : List (Lift n)) (cut : ℕ) :=
  (cost N P ρ * price p cut ρ) * shiftCost N P y b

omit [NeZero n] in
include hρ in
theorem weight_nn (N P : ℕ) (y b : Site m) (list : List (Lift n)) (cut : ℕ) :
    0 ≤ weight N P ρ y b list cut :=
  mul_nonneg (mul_nonneg (cost_nn hρ N P) (price_nn _ _ _)) shift_nn

variable {list : List (Lift n)} (fit : ∀ a ∈ list, a.fits loc y b)

include proj hρ fit in
theorem reserve (N P : ℕ) (cut : ℕ) :
    weight N P ρ y b list cut * Real.exp (ρ*dist y b) ≤
      charge N P ρ * full list (3*ρ) := by
  have e : price list cut ρ * Real.exp ((2*ρ)*dist y b) ≤ full list (3*ρ) := by
    rw [show 3*ρ = ρ+2*ρ by ring]
    exact budget proj (by positivity) fit _ _
  have u : shiftCost N P y b ≤ moment ρ (P*N) * Real.exp (ρ*dist y b) :=
    absorb hρ (dist_nn _ _) _
  rw [show 2*ρ = ρ+ρ by ring,add_mul,Real.exp_add] at e
  unfold weight charge
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (mul_nonneg (cost_nn hρ N P) (price_nn list cut ρ))) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e
    (mul_nonneg (cost_nn hρ N P) (moment_nn hρ _)))
  exact le_of_eq (by ring)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.charge
#print axioms XuGap.SourceWeights.charge_nn
#print axioms XuGap.SourceWeights.weight
#print axioms XuGap.SourceWeights.weight_nn
#print axioms XuGap.SourceWeights.reserve
