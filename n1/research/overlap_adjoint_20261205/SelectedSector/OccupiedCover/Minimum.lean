import OccupiedCover.Packing
import OccupiedCover.Connected

/-! The exact minimum of the number of native balls whose union is connected and covers the support, as on page 44 of Part I. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

theorem whole (n : ℕ) [NeZero n] : joins (Finset.univ : Finset (Site n)) := by
  have e : (Finset.univ : Finset (Site n)) = actualSiteBall n 0 := by
    ext y
    simp only [Finset.mem_univ,true_iff]
    let r : Index := fun i => (y i).val
    have he : torusShift 0 r = y := by ext i; simp [r,torusShift]
    rw [← he]
    exact shiftInBall _ _ _ (by
      intro i
      have h := (y i).val_lt
      simp only [r,abs_le]
      omega)
  rw [e]
  exact ball_joins _ _

def coverNumber (b : ℕ) (s : Finset (Site n)) : ℕ :=
  sInf {k | ∃ K, joins (region b K) ∧ s ⊆ region b K ∧ K.card = k}

theorem realize (b : ℕ) (s : Finset (Site n)) :
    ∃ K, joins (region b K) ∧ s ⊆ region b K ∧ K.card = coverNumber b s := by
  refine Nat.sInf_mem (s := {k | ∃ K, joins (region b K) ∧ s ⊆ region b K ∧ K.card = k}) ?_
  exact ⟨_,Finset.univ,(whole n).region b,(Finset.subset_univ _).trans (inside _ _),rfl⟩

theorem pay_cover {K s : Finset (Site n)} (hc : joins (region b K)) (h : s ⊆ region b K) :
    coverNumber b s ≤ K.card :=
  Nat.sInf_le ⟨K,hc,h,rfl⟩

theorem cover_mono {s t : Finset (Site n)} (h : s ⊆ t) :
    coverNumber b s ≤ coverNumber b t := by
  obtain ⟨K,hK,c,e⟩ := realize b t
  exact (pay_cover hK (h.trans c)).trans_eq e

theorem cover_span {s : Finset (Site n)} (hx : x ∈ s) (hy : y ∈ s) (b : ℕ) :
    nativeSupDist x y < coverNumber b s * (2*b+1) := by
  obtain ⟨K,hK,c,e⟩ := realize b s
  rw [← e]
  exact diameter hK (Finset.Subset.refl _) (c hx) (c hy)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.whole
#print axioms XuGap.OccupiedCover.coverNumber
#print axioms XuGap.OccupiedCover.realize
#print axioms XuGap.OccupiedCover.pay_cover
#print axioms XuGap.OccupiedCover.cover_mono
#print axioms XuGap.OccupiedCover.cover_span
