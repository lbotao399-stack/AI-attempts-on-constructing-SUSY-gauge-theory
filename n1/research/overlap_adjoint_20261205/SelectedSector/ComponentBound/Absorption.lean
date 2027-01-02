import ComponentBound.Polynomial

/-! After the cover payment, expose the ratio weights, joint ordinary bill and the exponential per distinct old block. No new loss per unsigned factor is introduced. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open scoped ENNReal
open Guarded (factor fourth)
variable {K R D B μ : ℝ} {d n : ℕ}
open PhysicalWindows (Coordinate)
open Step17Source.Occupied.Marked
open MovingIntegral (Limit)
variable {l m : ℕ} {I Γ J : Type} [Fintype I] [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I) (order : J × Fin 3 ≃ I) (sel : Finset J)
    (x : RatioLabel (Coordinate (l*m)) I → ℝ)
    {β : ℂ} {f : ℕ} {η : ℝ}
    (hn : ∀ i, 0 ≤ x (lab i)) (hu : ∀ i, x (lab i) ≤ 1)
    (hk : 0 < K) (hr : 12*K ≤ R^2) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hc : phase β (Fintype.card I) ≤ Real.exp (η*f))

variable {Z U ρ : ℝ} {q : ℕ}

include hn hk hd hb in
theorem absorbed (n : ℕ) (hz : 0 ≤ Z) (hu' : 0 ≤ U) (size : (Fintype.card I:ℝ) ≤ U*f)
    (cost : D ≤ Z*(1+f:ℝ)^q) (hρ : 0 < ρ) :
    scalar lab sel x K R η D B n f ≤ prefactor K Z U ρ q n * Real.exp ((η+ρ)*f) *
      B * (∏ i, Real.exp (2+8*K)*x (lab i)) * Real.exp (-R^2/(32*K)*sel.card) := by
  let a := ∏ i, Real.exp (2+8*K)*x (lab i)
  have ha : 0 ≤ a := Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (hn i)
  have e := polynomial hk hz hu' hd size cost hρ n
  unfold scalar
  rw [add_mul η ρ,Real.exp_add (η*f) (ρ*f)]
  refine le_trans (b := (D^n*moment K n (Fintype.card I)) *
    (Real.exp (η*f)*B*a*Real.exp (-R^2/(32*K)*sel.card))) (le_of_eq (by unfold a; ac_rfl)) ?_
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
  unfold a
  ac_rfl

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.absorbed
