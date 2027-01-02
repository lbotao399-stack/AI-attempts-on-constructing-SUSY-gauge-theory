import RatioGas.Tails

/-! An arbitrary collection of nonnegative terms may use a common bound. Neither its integrand nor its retained coordinates need be constant across the selection. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
  (S : Finset (Site m)) (z : Site m) (r : ℕ) {v : Finset I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {α R : ℝ} (ha : 0 ≤ α)
variable (hR : 0 < R) (b : budget A r p α R) (small : volume r*R ≤ 1)

variable (f : Finset I → ℝ) {C : ℝ} (hf : ∀ v, 0 ≤ f v)
  (maj : ∀ v, f v ≤ C * ∏ i ∈ v, p i) (hc : 0 ≤ C)

def Bounds (α R C : ℝ) : Prop :=
  (∀ S d, Summable (anchored A S r f α d) ∧
    (∑' v, anchored A S r f α d v) ≤ C * Real.exp (α * coverNumber r S) *
      (volume r*R)^d * Real.exp ((volume r)⁻¹*S.card)) ∧
  ∀ z d, Summable (pointed A z r f α d) ∧
    (∑' v, pointed A z r f α d v) ≤ C * R * (volume r*R)^d

include hp ha hR small b hf maj hc in
theorem bounds : Bounds A r f α R C :=
  ⟨fun S => anchor_bound A S r p hp ha hR b small f hf maj hc,
    fun z => point_bound A z r p hp ha hR b small f hf maj hc⟩

def Control (α R : ℝ) : Prop :=
  0 < R ∧ volume r*R ≤ 1/2 ∧ (∀ i, 0 ≤ p i) ∧ budget A r p α R

include ha hf maj hc in
theorem Control.bounds (e : Control A r p α R) : Bounds A r f α R C :=
  RatioGas.bounds A r p e.2.2.1 ha e.1 e.2.2.2 (e.2.1.trans (by norm_num)) f hf maj hc

theorem Control.reduce {p' : I → ℝ} (e : Control A r p α R)
    (n : ∀ i, 0 ≤ p' i) (u : ∀ i, p' i ≤ p i) :
    Control A r p' α R := by
  refine ⟨e.1,e.2.1,n,fun z K v => le_trans ?_ (e.2.2.2 z K v)⟩
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (u i) (Real.exp_nonneg _)

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.Bounds
#print axioms XuGap.RatioGas.bounds
#print axioms XuGap.RatioGas.Control
#print axioms XuGap.RatioGas.Control.bounds
#print axioms XuGap.RatioGas.Control.reduce
