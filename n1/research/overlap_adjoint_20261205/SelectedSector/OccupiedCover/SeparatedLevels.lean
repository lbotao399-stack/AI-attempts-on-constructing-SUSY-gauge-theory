import OccupiedCover.Ball

/-! Each block of consecutive distance levels forces a different old center. All witnesses stay in a controlled neighbourhood of the root. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

def region (b : ℕ) (K : Finset (Site n)) := K.biUnion (actualSiteBall b)

theorem mem_region {K : Finset (Site n)} :
    x ∈ region b K ↔ ∃ u ∈ K, nativeSupDist u x ≤ b := by
  simp [region, in_ball]

omit [NeZero n] in
theorem region_mass (K : Finset (Site n)) (b : ℕ) :
    (region b K).card ≤ K.card*(2*b+1)^4 :=
  Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => ballCard _ _)

theorem distance_head (x y z : Site n) (h : nativeSupDist y z ≤ b) :
    nativeSupDist x y ≤ nativeSupDist x z + b :=
  (distance_add _ _ _).trans (Nat.add_le_add_left ((distance_reverse _ _).trans h) _)

theorem many_centers {K s : Finset (Site n)} (hs : joins s) (cov : s ⊆ region b K)
    (hx : x ∈ s) (hy : y ∈ s) (L : ℕ)
    (d : ∀ i < L, i * (2*b+1) ≤ nativeSupDist x y)
    (rad : ∀ i < L, i * (2*b+1) + b ≤ a) :
    L ≤ (K.filter (fun u => nativeSupDist x u ≤ a)).card := by
  have h (i : Fin L) : ∃ u ∈ K,
      i.val * (2*b+1) ≤ nativeSupDist x u + b ∧ nativeSupDist x u ≤ i.val * (2*b+1) + b := by
    obtain ⟨z,hz,e⟩ := hs.level hx hy (d i.val i.isLt)
    obtain ⟨u,hu,k⟩ := mem_region.mp (cov hz)
    refine ⟨u,hu,?_,?_⟩
    · rw [← e]
      exact (distance_add _ _ _).trans (Nat.add_le_add_left k _)
    · rw [← e]
      exact distance_head _ _ _ k
  choose f hf lo up using h
  have lt (i j : Fin L) (p : i < j) : nativeSupDist x (f i) < nativeSupDist x (f j) := by
    have e := Nat.mul_le_mul_right (2*b+1) (show i.val + 1 ≤ j.val from p)
    rw [Nat.add_mul,one_mul] at e
    have v := up i
    have w := lo j
    omega
  rw [← Fintype.card_fin L,← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun i _ => Finset.mem_filter.mpr
    ⟨hf i,(up i).trans (rad i.val i.isLt)⟩) ?_
  intro i _ j _ e
  exact (show StrictMono (fun i => nativeSupDist x (f i)) from fun _ _ g => lt _ _ g).injective
    (congrArg (nativeSupDist x) e)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.region
#print axioms XuGap.OccupiedCover.mem_region
#print axioms XuGap.OccupiedCover.region_mass
#print axioms XuGap.OccupiedCover.distance_head
#print axioms XuGap.OccupiedCover.many_centers
