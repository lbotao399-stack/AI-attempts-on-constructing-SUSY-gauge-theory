import RatioSupport.Reads

/-! Connected cover number for the union about every ordered coordinate. The second term measures actual jump distances, without a range truncation. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)

def tilesPerRead (H : ℕ) := (2*H+1)^4 + 1

theorem cover (hr : 0 < r) (H : ℕ) (i : G) (l : List G) :
    coverNumber r (reads cell H r (i::l)) * r ≤
      (i::l).length * (tilesPerRead H * r) + jumps cell i l := by
  induction l generalizing i with
  | nil =>
    have a : reads cell H r [i] = actualSiteBall (H*r) (cell i) := by simp [reads,region]
    rw [a,jumps,add_zero,List.length_singleton,one_mul]
    exact Nat.mul_le_mul_right _ ((halo hr H _).trans (Nat.le_add_right _ _))
  | cons k l ih =>
    rw [cons,List.length_cons,add_mul,one_mul,jumps]
    apply (attach hr H (head cell H r k l) (cell i)).trans
    have e := ih k
    unfold tilesPerRead at *
    omega

theorem budget {α σ τ : ℝ} (ha : 0 ≤ α) (ht : 0 ≤ τ) (hr : 0 < r)
    (large : α ≤ (σ/4-τ) * r)
    {i : G} {l : List G} (hit : y ∈ reads cell H r (i::l)) :
    α * coverNumber r (reads cell H r (i::l)) + τ * nativeSupDist y (cell i) ≤
      τ*H*r + (i::l).length * (α * tilesPerRead H) + σ/4 * jumps cell i l := by
  have c := Nat.cast_le (α:=ℝ) |>.mpr (cover cell hr H i l)
  have d := Nat.cast_le (α:=ℝ) |>.mpr (reach cell hit)
  push_cast at c d ⊢
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < r by exact_mod_cast hr)
  linarith only [mul_le_mul_of_nonneg_left c ha,
    mul_le_mul_of_nonneg_left d (show 0 ≤ τ*r by positivity),
    mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α:=ℝ) (jumps cell i l))]

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.tilesPerRead
#print axioms XuGap.RatioSupport.cover
#print axioms XuGap.RatioSupport.budget
