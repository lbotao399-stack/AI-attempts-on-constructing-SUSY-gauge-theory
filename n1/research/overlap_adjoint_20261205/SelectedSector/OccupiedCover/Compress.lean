import OccupiedCover.Packing

/-! The old cover of radius at most twice the output radius costs one center plus its count divided by the blocking width, before fixed neighbourhoods. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

variable {L : ℕ}

theorem compress {K s : Finset (Site n)} (hs : joins s) (cov : s ⊆ region a K)
    (hb : 0 < b) (ha : a ≤ 2*b) (L : ℕ) :
    ∃ w ⊆ s, s ⊆ region (10*b*L) w ∧ w.card * L ≤ L + K.card := by
  classical
  obtain ⟨w,sub,sep,c⟩ := spaced s (10*b*L)
  refine ⟨w,sub,c,?_⟩
  by_cases small : w.card ≤ 1
  · exact (Nat.mul_le_mul_right L small).trans (by simp)
  let bag := fun x => K.filter (fun u => nativeSupDist x u ≤ 5*b*L)
  have many (x) (hx : x ∈ w) : L ≤ (bag x).card := by
    obtain ⟨y,hy,e⟩ := Finset.exists_mem_ne (lt_of_not_ge small) x
    have d := sep x hx y hy (Ne.symm e)
    have r (i) (hi : i < L) : i*(2*a+1)+a ≤ 5*b*L := by
      rw [mul_comm (5*b)]
      have t := Nat.mul_le_mul (show i+1 ≤ L from hi) (show 2*a+1 ≤ 5*b by omega)
      rw [Nat.add_mul, one_mul] at t
      omega
    refine many_centers hs cov (sub hx) (sub hy) L ?_ r
    intro i hi
    have k := r i hi
    have g := Nat.mul_le_mul_right L (show 5*b ≤ 10*b by omega)
    omega
  have dis : (↑w : Set (Site n)).PairwiseDisjoint bag := by
    intro i hi j hj ne
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    have d := (distance_add i u j).trans (add_le_add (Finset.mem_filter.mp hu).2
      ((distance_reverse _ _).trans (Finset.mem_filter.mp hv).2))
    have far := sep _ hi _ hj ne
    rw [show 5*b*L+5*b*L = 10*b*L by ring] at d
    exact (not_le_of_gt far) d
  have subK : w.biUnion bag ⊆ K := by
    intro i hi
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hx).1
  have bd := (Finset.sum_le_sum many).trans
    ((Finset.card_biUnion dis).symm.trans_le (Finset.card_le_card subK))
  simp only [Finset.sum_const,smul_eq_mul] at bd
  omega

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.compress
