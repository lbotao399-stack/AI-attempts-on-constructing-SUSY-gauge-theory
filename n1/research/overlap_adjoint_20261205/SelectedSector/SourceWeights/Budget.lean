import SourceWeights.Prices

/-! The row and column comparison uses the charged lift length before taking an absolute sum. A rejected winding label pays zero without affecting the other labels. -/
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

variable {σ : ℝ} (hs : 0 ≤ σ)

include proj hs in
theorem lift_budget (fit : a.fits loc y b) (cut : ℕ) (ρ : ℝ) :
    a.price cut ρ * Real.exp (σ * nativeSupDist (anchor y) (anchor b)) ≤
      a.weight (ρ+σ) := by
  by_cases h : a.length ≤ cut
  · simp only [Lift.price,if_pos h,Lift.weight,mul_assoc,← Real.exp_add,add_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Lift.dist proj _ fit)) hs))) (abs_nonneg _)
  rw [Lift.price,if_neg h,zero_mul]
  exact a.weight_nn

def value (p : List (Lift n)) (cut : ℕ) (i j : Fin 3) (V : Config n) :=
  ∑ k : Fin p.length, (p.get k).value cut i j V

def price (p : List (Lift n)) (cut : ℕ) (ρ : ℝ) :=
  ∑ k : Fin p.length, (p.get k).price cut ρ

def full (p : List (Lift n)) (ρ : ℝ) :=
  ∑ k : Fin p.length, (p.get k).weight ρ

omit [NeZero n] in
theorem price_nn (p : List (Lift n)) (cut : ℕ) (ρ : ℝ) : 0 ≤ price p cut ρ :=
  Finset.sum_nonneg fun _ _ => Lift.price_nn _ _

variable {list : List (Lift n)} (fit : ∀ a ∈ list, a.fits loc y b)

include proj hs fit in
theorem budget (cut : ℕ) (ρ : ℝ) :
    price list cut ρ * Real.exp (σ * nativeSupDist (anchor y) (anchor b)) ≤
      full list (ρ+σ) := by
  rw [price,Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => lift_budget proj hs (fit _ (list.get_mem k)) cut ρ

include ht lt hd proj vel hρ fit in
theorem sum_price (cut : ℕ) (i j : Fin 3) :
    marked N x t (rotation N*D*tau P o y) (cost N P ρ * price list cut ρ)
      (fun v => value list cut i j (U v)) := by
  rw [price,Finset.mul_sum]
  exact WindowJets.total (fun k v => (list.get k).value cut i j (U v)) _
    (fun k => lift_price ht lt hd proj vel hρ (fit _ (list.get_mem k)) cut i j)

end
end XuGap.SourceWeights
#print axioms XuGap.SourceWeights.lift_budget
#print axioms XuGap.SourceWeights.value
#print axioms XuGap.SourceWeights.price
#print axioms XuGap.SourceWeights.full
#print axioms XuGap.SourceWeights.price_nn
#print axioms XuGap.SourceWeights.budget
#print axioms XuGap.SourceWeights.sum_price
