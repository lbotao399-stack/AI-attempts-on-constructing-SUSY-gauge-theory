import OccupiedCover.ReadHit
import RetainedPaths.Items

/-! Keep only the words anchored at a specified fine site in the positive price. The occurrence lists and the signed evaluation are unchanged. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {Ω K Y I E : Type} {α s q h B R η : ℝ} {d : I → ℕ}
    [Fintype K] [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (d i) ↪ K) (k : ℕ)
    {a m : ℕ} [NeZero m] (root : I → Site m) (old : I → Finset (Site m)) (c : E → I → ℂ)

def anchorPay (a : ℕ) (width η : ℝ) (degree : I → ℕ) : Prop :=
  ∀ x u (v : Finset I), (∀ i ∈ v, root i = u) →
    ∑ i ∈ v, Real.exp (coverNumber a (old i)) * ‖c x i‖ * width^(degree i) ≤ η

abbrev labels (h : ℝ) := indices A C key k h 1

def raw (t : labels A C key k h) := paidCost A C (key t.1) k t.2

variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)

include ha pr cap hs hb cut op p sq in
theorem one_anchor (pay : anchorPay root old c a (widthCost s q 1 B/R^3) η d)
    (x : E) (u : Site m) (v : Finset (labels A C key k h)) (loc : ∀ t ∈ v, root t.1 = u) :
    ∑ t ∈ v, Real.exp (coverNumber a (old t.1)) * ‖c x t.1‖ * raw A C key k t ≤ η := by
  let w := fun i => if root i = u then Real.exp (coverNumber a (old i)) * ‖c x i‖ else 0
  have pos (i) : 0 ≤ w i := by unfold w; split <;> positivity
  have z (f : Finset I) : ∑ i ∈ f, w i * (widthCost s q 1 B/R^3)^(d i) ≤ η := by
    simp only [w,ite_mul,zero_mul,← Finset.sum_filter]
    exact pay x u _ (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨sm,r⟩ := index_sum A C key k ha zero_le_one pr cap hs hb cut op p sq w pos z
  refine le_trans ?_ ((sm.sum_le_tsum v (fun t _ => mul_nonneg (pos _)
    (paidCost_nonneg _ _ _ _ ha zero_le_one _))).trans r)
  refine Finset.sum_le_sum fun t ht => ?_
  simp only [w,if_pos (loc t ht),raw,le_refl]

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.anchorPay
#print axioms XuGap.OccupiedCover.labels
#print axioms XuGap.OccupiedCover.raw
#print axioms XuGap.OccupiedCover.one_anchor
