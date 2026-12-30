import RetainedPaths.Items
import RetainedPaths.WordCover

/-! Realize the charged cover on all words. The implication for the coefficient of a word keeps any separate input dependence explicit. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths ActualFiniteSU2OverlapU01
variable {Ω K Y I : Type} {α h χ : ℝ} {n : I → ℕ}
    [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (n i) ↪ K) (k : ℕ)
    {m : ℕ} [NeZero m] {U : Ω → Config m} {X : K → Site m} {Z : Y → Site m} {b : ℕ}

def recorded (U : Ω → Config m) (X : K → Site m) (Z : Y → Site m)
    (b : ℕ) (h χ : ℝ)
    (D : ∀ u : indices A C key k h χ, Fin (n u.1) → chains m) : Prop :=
  ∀ u : indices A C key k h χ, footprints U (X ∘ key u.1) Z b χ u.2.val (D u)

variable {D : ∀ u : indices A C key k h χ, Fin (n u.1) → chains m}

theorem records (ha : 0 ≤ α) (hb : 0 < b) (hc : 0 ≤ χ) (e : 8*χ ≤ α*b)
    (hk : (k:ℝ)+1 ≤ α*b) (o : routes U X Z A) (p : routes U X X C) :
    ∃ D, recorded A C key k U X Z b h χ D := by
  refine Classical.axiomOfChoice (fun u : indices A C key k h χ => ?_)
  exact cover_exists ha hb hc e hk
    (A := restrictOpen A (key u.1)) (C := restrictPair C (key u.1))
    (fun i => o (key u.1 i)) (fun i j => p (key u.1 i) (key u.1 j)) u.2.val

theorem recorded.cost (r : recorded A C key k U X Z b h χ D)
    (u : indices A C key k h χ) :
    expense χ (D u) u.2.val ≤ itemWeight A C key k u :=
  (r u).charge

theorem recorded.read (r : recorded A C key k U X Z b h χ D)
    (u : indices A C key k h χ) (a : Ω → I → ℂ) (y : Finset Y) (x z : Ω)
    (i : a x u.1 = a z u.1)
    (e : ∀ l : Link m, covers (X ∘ key u.1) b (D u) l.1 → U x l = U z l) :
    item A C key k a u y x = item A C key k a u y z := by
  unfold item coefficient
  rw [i,(r u).read x z e]

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.recorded
#print axioms XuGap.RetainedPaths.records
#print axioms XuGap.RetainedPaths.recorded.cost
#print axioms XuGap.RetainedPaths.recorded.read
