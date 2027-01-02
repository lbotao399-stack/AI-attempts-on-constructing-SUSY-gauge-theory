import OccupiedCover.LengthRoster
import OccupiedCover.OccupiedHit

/-! Occupied Components (2), with no division or implicit rounding. The fine length and connected cover of the actual support are paid on the same label. -/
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

omit [Fintype K] in
theorem component_bound (o : Index) (H b : ℕ)
    (r : recorded A C key k U X Z a h 1 D)
    (z : shortEnough A C key k a D)
    (hb : 0 < b) (ha : a ≤ 2*b) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    (t : labels A C key k h) :
    (L:ℝ) * coverNumber b (sites A C key k old o b H X a D t) * a ≤
      (tileCount H:ℝ) * (((L:ℝ) + coverNumber a (old t.1) + 2*(d t.1:ℝ))*a +
        2*lengthSum A C key k t) := by
  have u := component_price (X := X ∘ key t.1) (D := D t) o H hb ha (occ t.1)
    (fun i => (r t i).joined) (Finset.Subset.refl _)
  have g : (L:ℝ) * coverNumber b (sites A C key k old o b H X a D t) ≤
      (tileCount H:ℝ) * ((L:ℝ) + coverNumber a (old t.1) + ((∑ i, (D t i).size : ℕ) : ℝ)) := by
    unfold sites
    exact_mod_cast u
  refine (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg a)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [z t]) (Nat.cast_nonneg _)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.component_bound
