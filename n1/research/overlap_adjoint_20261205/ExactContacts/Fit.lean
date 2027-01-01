import ExactContacts.Screen
import WeightTurn.Block

/-! # Non-winding pairs and the exact site kernel -/

noncomputable section
open scoped Classical
open LatticeGap LatticeDag.Symmetry LatticeDag.Ordered
open XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

variable {n t : ℕ}

theorem screen_nested (h : n ≤ t) (P : Raw) : screen t (screen n P) = screen n P := by
  apply WeightTurn.ext_coeff
  intro l
  rw [screen_coeff,screen_coeff]
  by_cases a : fits n (l.map mark)
  · rw [if_pos (fits_mono a h)]
  rw [if_neg a,ite_self]

theorem screen_pair {p q : Factor} (h : fitsPair n (mark p).2 (mark q).2)
    [NeZero n] (he : Even n) (U : Config n) (x : Site n) :
    pairAt U x p q = Wick.pairing p q := by
  rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;>
    try exact matching U x (by trivial)
  rcases h with ⟨μ,a⟩|⟨b,r⟩
  · simp [pairAt,kernel_axis_odd he U d f μ a,Wick.pairing,Wick.metric,zero_axis d f μ a]
  exact nested_kernel U x b r α β i j

theorem screen_site [NeZero n] (he : Even n) (U : Config n) (x : Site n)
    {a : ℝ} (ha : 0 < a) {P : Raw} (h : screen n P = P) :
    order (polyAt a U x P) = polyAt a U x (plainAt a P) + unitAt a P • (1 : Obs n) := by
  suffices z : remainder U x (Wick.scaleBy a (-1) (screen n P)) = 0 by
    rw [h] at z
    rw [site_formula ha,z,map_zero,add_zero]
  clear h
  induction P using by_words with
  | word l =>
    change remainder U x (Wick.scaleBy a (-1) (screen n (word l))) = 0
    rw [screen_word]
    split
    · next b =>
        have z := List.pairwise_map.mp b
        have g : l.Pairwise (fun p q => pairAt U x p q = Wick.pairing p q) :=
          List.Pairwise.imp (fun {_ _} y => screen_pair y he U x) z
        have c : wick fermion (pairAt U x) (word l) = wick fermion Wick.pairing (word l) :=
          wick_agree (site_supported U x) pairing_supported g
        rw [Wick.scaleBy_word ha,map_smul,remainder_apply,c,sub_self,smul_zero]
    simp
  | add P Q u v => rw [map_add,map_add,map_add,u,v,zero_add]
  | smul c P u => rw [map_smul,map_smul,map_smul,u,smul_zero]

theorem screen_retained (n : ℕ) (P : Raw) : screen n P ∈ retainedSpace := by
  induction P using by_words with
  | word l =>
    change screen n (word l) ∈ retainedSpace
    rw [screen_word]
    split
    · next h => exact Submodule.subset_span ⟨l,fits_retained h,rfl⟩
    exact zero_mem _
  | add P Q u v => rw [map_add]; exact add_mem u v
  | smul c P u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem screen_fixed {P : Raw} (h : P ∈ retainedSpace) {k : ℕ} (p : P ∈ rawDim k)
    (b : k < 6 + 2*n) : screen n P = P := by
  rw [Wick.expand_raw p,map_sum]
  refine Finset.sum_congr rfl fun l u => ?_
  rw [map_smul,screen_word]
  by_cases s : retained l
  · rw [if_pos (fits_short s (lt_of_le_of_lt ((Wick.in_roster k l).mp u) b))]
  rw [off_retained h s,zero_smul,zero_smul]

end ExactContacts
