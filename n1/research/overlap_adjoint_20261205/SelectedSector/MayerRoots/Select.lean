import MayerRoots.Exchange

/-! Keep any subcollection of the attached selections, with optional phases or cover weights. Absolute convergence controls the selected signed integral. -/
namespace XuGap.MayerRoots
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open RatioGas (Control volume Bounds attached anchored pointed)
open MayerDerivatives (cost speed)
open SourceWeights (moment)
open scoped Classical
variable {m : ℕ} [NeZero m] {J : Type} {n P N r : ℕ} {o : Site m}
    {A : J → Finset (Site m)} {S : Finset (Site m)} {v : Finset J}
    {α C L : ℝ} {p a : J → ℝ}
open MeasureTheory

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [Countable J] {B : ℝ}
  {F : Finset J → X → ℂ}
  (h : ∀ v, Integrable (F v) ν) (w : Finset J → ℂ)

include h in
theorem select {b : Finset J → ℝ} (s : Summable b) (u : (∑' v, b v) ≤ B)
    (e : ∀ v, ‖w v‖ * (∫ z, ‖F v z‖ ∂ν) ≤ b v) :
    Exchange ν B (fun v z => w v * F v z) := by
  have m (v) : (∫ z, ‖w v * F v z‖ ∂ν) ≤ b v := by
    simp_rw [norm_mul,integral_const_mul]
    exact e v
  have t := Summable.of_nonneg_of_le (fun v => integral_nonneg fun z => norm_nonneg _) m s
  exact exchange (fun v => (h v).const_mul _) t ((t.tsum_le_tsum m s).trans u)

include h in
theorem selected (a : Small A r o (fun v => ∫ z, ‖F v z‖ ∂ν) α L C) (d : ℕ)
    (e : ∀ v, ‖w v‖ ≤ pointed A o r (fun _ => 1) α d v) :
    Exchange ν (C * Real.exp (-(L/1600)*r*(d+1))) (fun v z => w v * F v z) := by
  refine select h w (a d).1 (a d).2 fun v => ?_
  refine (mul_le_mul_of_nonneg_right (e v) (integral_nonneg fun _ => norm_nonneg _)).trans_eq ?_
  unfold pointed
  split <;> ring

include h in
theorem region (a : Tails A r o (fun v => ∫ z, ‖F v z‖ ∂ν) α L C) (d : ℕ)
    (ho : o ∈ S) (e : ∀ v, ‖w v‖ ≤ anchored A S r (fun _ => 1) α d v) :
    Exchange ν (C * Real.exp ((α+1) * coverNumber r S) * (volume r*L)^d *
      Real.exp ((volume r)⁻¹*S.card)) (fun v z => w v * F v z) := by
  refine select h w (a.1 S ho d).1 (a.1 S ho d).2 fun v => ?_
  refine (mul_le_mul_of_nonneg_right (e v) (integral_nonneg fun _ => norm_nonneg _)).trans_eq ?_
  unfold anchored
  split <;> ring

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.select
#print axioms XuGap.MayerRoots.selected
#print axioms XuGap.MayerRoots.region
