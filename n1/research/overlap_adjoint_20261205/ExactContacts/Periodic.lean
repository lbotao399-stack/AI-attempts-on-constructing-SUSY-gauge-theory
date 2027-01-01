import ExactContacts.CoverSite
import ExactContacts.Seed

/-!
# Same polynomial and unit correction on A and P

The two physical fields have different spin boundary conditions.
No magnetic Pfaffian or sign assumption is used. The matrix identity
is evaluated at each site of the whole cover, including both seams.
-/

noncomputable section
open GoT LatticeGap LatticeDag.Ordered XuGap.ActualFiniteSU2OverlapU01
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

theorem pair_agrees (he : Even n) (U : Config (2*n)) (x : Site (2*n))
    {p q : Factor} (a : fitsPair n (mark p).2 (mark q).2) :
    pair U x p q = Wick.pairing p q := by
  rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;>
    try solve | simp [pair,Wick.pairing,Wick.metric]
  rcases a with ⟨μ,t⟩|⟨b,h⟩
  · simp [pair,odd he U (d := d) (f := f) t (x,α,i) (x,β,j) rfl,
      Wick.pairing,Wick.metric,zero_axis d f μ t]
  rw [pair,bilinear U h (x,α,i) (x,β,j) rfl]
  exact nested_kernel U x b (fun μ => lt_of_lt_of_le (h μ) (by omega)) α β i j

theorem at_screen (he : Even n) (U : Config (2*n)) (x : Site (2*n)) {a : ℝ} (ha : 0 < a)
    {P : Raw} (p : screen n P = P) :
    wick fermion (pair U x) (Wick.scaleBy a (-1) P) =
      wick fermion Wick.pairing (Wick.scaleBy a (-1) P) := by
  rw [← p]
  clear p
  induction P using by_words with
  | word l =>
    change wick fermion (pair U x) (Wick.scaleBy a (-1) (screen n (word l))) =
      wick fermion Wick.pairing (Wick.scaleBy a (-1) (screen n (word l)))
    rw [screen_word]
    split
    · next b =>
        have v := List.pairwise_map.mp b
        rw [Wick.scaleBy_word ha,map_smul,map_smul]
        exact congrArg _ (wick_agree (supported U x) pairing_supported
          (List.Pairwise.imp (fun {_ _} e => pair_agrees he U x e) v))
    simp
  | add P Q u v => rw [map_add,map_add,map_add,map_add,u,v]
  | smul c P u => rw [map_smul,map_smul,map_smul,map_smul,u]

theorem periodic_site (he : Even n) (U : Config n) (x : Site (2*n)) {a : ℝ} (ha : 0 < a)
    {P : Raw} (p : screen n P = P) :
    order (Magnetic.polyAt a U x P) =
      Magnetic.polyAt a U x (plainAt a P) + unitAt a P • (1 : Obs n) := by
  rw [units,formula,at_screen he _ _ ha p,units,plain_apply,Wick.scaleBy_inv ha,
    Wick.clean_apply,map_sub,map_smul,map_one,unit_apply,sub_add_cancel]

end ExactContacts.Cover
