import RatioSupport.Halo

/-! The union of the actual periodic halos, retaining the complete ordered list for the length charge. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)

def reads (cell : G → Site m) (H r : ℕ) (l : List G) :=
  region (H*r) (l.map cell).toFinset

def jumps (cell : G → Site m) (i : G) : List G → ℕ
  | [] => 0
  | k::l => nativeSupDist (cell i) (cell k) + jumps cell k l

theorem head (H r : ℕ) (i : G) (l : List G) : cell i ∈ reads cell H r (i::l) :=
  inside _ ((List.map cell (i::l)).toFinset) (by simp)

omit [NeZero m] in
theorem cons (H r : ℕ) (i : G) (l : List G) :
    reads cell H r (i::l) = actualSiteBall (H*r) (cell i) ∪ reads cell H r l := by
  simp [reads,region,Finset.biUnion_insert]

theorem reach {i : G} {l : List G} (hit : y ∈ reads cell H r (i::l)) :
    nativeSupDist y (cell i) ≤ H*r + jumps cell i l := by
  induction l generalizing i with
  | nil =>
    simp [reads,region] at hit
    rw [distance_symm,jumps,add_zero]
    exact in_ball.mp hit
  | cons k l ih =>
    rw [cons] at hit
    rw [jumps]
    rcases Finset.mem_union.mp hit with v|v
    · exact (distance_reverse _ _).trans ((in_ball.mp v).trans (Nat.le_add_right _ _))
    have h := ih v
    have a := distance_add y (cell k) (cell i)
    rw [distance_symm (cell k) (cell i)] at a
    omega

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.reads
#print axioms XuGap.RatioSupport.jumps
#print axioms XuGap.RatioSupport.head
#print axioms XuGap.RatioSupport.cons
#print axioms XuGap.RatioSupport.reach
