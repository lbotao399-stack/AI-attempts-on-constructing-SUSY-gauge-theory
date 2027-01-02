import OccupiedCover.Spare

/-! Site bound before integration on the selected chart. The price of each output is paid after summing the signed table at its own retained label. -/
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

def sites (X : K → ActualFiniteSU2OverlapU01.Site (L*n)) (a : ℕ)
    (D : ∀ t : labels A C key k h, Fin (d t.1) → chains (L*n))
    (t : labels A C key k h) :=
  thick L n o H b (attached (old t.1) (X ∘ key t.1) (D t) a)

def multiplier (X : K → ActualFiniteSU2OverlapU01.Site (L*n)) (a : ℕ)
    (D : ∀ t : labels A C key k h, Fin (d t.1) → chains (L*n))
    (t : labels A C key k h) :=
  hitWeight b j δ z (sites A C key k old o b H X a D t) (span (fun t => old t.1) D a t)
    * spare A C key k t

variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)

include ha pr cap hs hb cut op p sq in
theorem occupied_hit (r : recorded A C key k U X Z a h 1 D)
    (pp : 0 ≤ δ) (large : 2*δ*(tileCount H:ℝ) ≤ L)
    (pos : 0 < b) (ma : a ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i l, anchor (X (key i l)) ∈ old i)
    (pay : anchorPay root old c a (widthCost s q 1 B/R^3) η d)
    (x : Ω) (v : Finset (labels A C key k h)) :
    (∑ t ∈ v, ∑ y, multiplier A C key k old o b H j z δ X a D t * ‖item A C key k c t y x‖) ≤
      hitCost L b H j δ η := by
  have budget (u : Site (L*n)) (w : Finset (labels A C key k h))
      (eq : ∀ t ∈ w, root t.1 = u) :
      ∑ t ∈ w, Real.exp (span (fun t => old t.1) D a t) * value A C key k c t x ≤ η := by
    refine (Finset.sum_le_sum (fun t _ => spare_read A C key k old c ha
      ((pow_pos pr 3).trans_le cap) op sq r t x)).trans ?_
    exact one_anchor A C key k root old c ha pr cap hs hb cut op p sq pay x u w eq
  have money := read_hit (I := labels A C key k h) (degree := fun t => d t.1)
    (L := L) (n := n) (a := a) (b := b)
    o H j (fun t => root t.1) (fun t => old t.1) (fun t => X ∘ key t.1)
    D z pp large pos ma hη (P := fun t => value A C key k c t x)
    (fun t => value_nn A C key k c t x) (fun t => base t.1) (fun t => occ t.1)
    (fun t i => (r t i).joined) budget v
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) money
  rw [multiplier,← Finset.mul_sum,mul_assoc]
  exact le_rfl

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.sites
#print axioms XuGap.OccupiedCover.multiplier
#print axioms XuGap.OccupiedCover.occupied_hit
