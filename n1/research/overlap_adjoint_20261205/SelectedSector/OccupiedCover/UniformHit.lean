import OccupiedCover.WorstField
import OccupiedCover.OccupiedHit

/-! Sum independent field suprema at the requested output site. The input bounds on the separate coefficients are taken before summing at each anchor. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {Ω K Y I : Type} {α s q h B R η : ℝ} {d : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a n L : ℕ} [NeZero n] [NeZero L] (root : I → Site (L*n)) (old : I → Finset (Site (L*n))) (c : Ω → I → ℂ)
variable {U : Ω → ActualFiniteSU2OverlapU01.Config (L*n)}
    {X : K → ActualFiniteSU2OverlapU01.Site (L*n)} {Z : Y → ActualFiniteSU2OverlapU01.Site (L*n)}
    {D : ∀ t : labels A C key k h, Fin (d t.1) → chains (L*n)}
variable (o : Index) (b H j : ℕ) (z : Site n) (δ : ℝ)
variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)

include ha pr cap hs hb cut op p sq in
theorem uniform_hit (r : recorded A C key k U X Z a h 1 D)
    (pp : 0 ≤ δ) (large : 2*δ*(tileCount H:ℝ) ≤ L)
    (pos : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i l, anchor (X (key i l)) ∈ old i)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hc : ∀ x i, ‖c x i‖ ≤ w i)
    (pay : ∀ u (f : Finset I), (∀ i ∈ f, root i = u) →
      ∑ i ∈ f, Real.exp (coverNumber a (old i)) * w i * (widthCost s q 1 B / R^3)^(d i) ≤ η)
    (v : Finset (labels A C key k h)) :
    (∑ t ∈ v, ∑ y, multiplier A C key k old o b H j z δ X a D t *
      (⨆ x, ‖item A C key k c t y x‖)) ≤ hitCost L b H j δ η := by
  let α₀ := fun _ : Unit => fun i => (w i:ℂ)
  have pay0 : anchorPay root old α₀ a (widthCost s q 1 B/R^3) η d := by
    intro _ u f e
    simpa only [α₀,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)] using pay u f e
  have budget (u : Site (L*n)) (f : Finset (labels A C key k h))
      (eq : ∀ t ∈ f, root t.1 = u) :
      ∑ t ∈ f, Real.exp (span (fun t => old t.1) D a t) * worst A C key k c t ≤ η := by
    refine (Finset.sum_le_sum (fun t _ => worst_price A C key k old c ha
      ((pow_pos pr 3).trans_le cap) op sq r hw hc t)).trans ?_
    simpa only [α₀,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)] using
      one_anchor A C key k root old α₀ ha pr cap hs hb cut op p sq pay0 () u f eq
  have money := read_hit (I := labels A C key k h) (degree := fun t => d t.1)
    (L := L) (n := n) (a := a) (b := b)
    o H j (fun t => root t.1) (fun t => old t.1) (fun t => X ∘ key t.1)
    D z pp large pos ma hη (P := worst A C key k c)
    (fun t => worst_nn A C key k c t) (fun t => base t.1) (fun t => occ t.1)
    (fun t i => (r t i).joined) budget v
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) money
  rw [multiplier,← Finset.mul_sum,mul_assoc]
  exact le_rfl

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.uniform_hit
