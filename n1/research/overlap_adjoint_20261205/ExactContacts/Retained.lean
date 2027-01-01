import ExactContacts.Patterns
import ExactContacts.Local

/-! # A single cutoff for an entire filtered space of fields -/

noncomputable section
open LatticeGap LatticeDag.Ordered LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

variable {n : ℕ} [NeZero n]

theorem retained_match (he : Even n) (U : Config n) (x : Site n) {p q : Factor}
    (h : admissiblePair (mark p).2 (mark q).2) (w : p.1.weight + q.1.weight < 6 + 2*n) :
    pairAt U x p q = Wick.pairing p q := by
  rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;>
    try exact matching U x (by trivial)
  rcases h with ⟨μ,a⟩|b
  · simp [pairAt,kernel_axis_odd he U d f μ a,Wick.pairing,Wick.metric,zero_axis d f μ a]
  simp only [Letter.weight] at w
  refine nested_kernel U x b (fun μ => ?_) α β i j
  exact lt_of_le_of_lt (Nat.add_le_add (List.count_le_length ..) (List.count_le_length ..))
    (show d.length + f.length < n by omega)

theorem retained_agree (he : Even n) (U : Config n) (x : Site n)
    {l : List Factor} (h : retained l) (w : wordWeight l < 6 + 2*n) :
    l.Pairwise (fun p q => pairAt U x p q = Wick.pairing p q) := by
  have a := List.pairwise_map.mp h
  clear h
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    change p.1.weight + wordWeight l < 6 + 2*n at w
    obtain ⟨b,c⟩ := List.pairwise_cons.mp a
    refine List.pairwise_cons.mpr ⟨fun q k => retained_match he U x (b q k) ?_,ih (by omega) c⟩
    exact lt_of_le_of_lt (Nat.add_le_add_left (Wick.letter_bound k) _) w

theorem off_retained {P : Raw} (h : P ∈ retainedSpace) {l : List Factor}
    (e : ¬retained l) : coeffL l P = 0 := by
  unfold retainedSpace at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨u,a,rfl⟩ := t
    exact (coeff_word l u).trans (if_neg fun m : u = l => e (m ▸ a))
  | zero => rw [map_zero]
  | add P Q _ _ u v => rw [map_add,u,v,zero_add]
  | smul c P _ u => rw [map_smul,u,smul_zero]

theorem retained_zero (he : Even n) (U : Config n) (x : Site n)
    {P : Raw} (h : P ∈ retainedSpace) {k : ℕ} (r : P ∈ rawDim k) (e : k < 6 + 2*n)
    {a : ℝ} (ha : 0 < a) :
    remainder U x (Wick.scaleBy a (-1) P) = 0 := by
  rw [Wick.expand_raw r,map_sum,map_sum]
  refine Finset.sum_eq_zero fun l u => ?_
  by_cases b : retained l
  · have w := lt_of_le_of_lt ((Wick.in_roster k l).mp u) e
    rw [map_smul,Wick.scaleBy_word ha,map_smul,map_smul,remainder_apply]
    have d : wick fermion (pairAt U x) (word l) = wick fermion Wick.pairing (word l) :=
      wick_agree (site_supported U x) pairing_supported (retained_agree he U x b w)
    rw [d,sub_self,smul_zero,smul_zero]
  rw [off_retained h b,zero_smul,map_zero,map_zero]

theorem retained_site (he : Even n) (U : Config n) (x : Site n)
    {P : Raw} (h : P ∈ retainedSpace) {k : ℕ} (r : P ∈ rawDim k) (e : k < 6 + 2*n)
    {a : ℝ} (ha : 0 < a) :
    order (polyAt a U x P) = polyAt a U x (plainAt a P) + unitAt a P • (1 : Obs n) := by
  rw [site_formula ha,retained_zero he U x h r e ha,map_zero,add_zero]

theorem retained_local {tr : Trajectory} (R : Renormalization tr) {i N : ℕ} {V : Label}
    (s : ∀ γ, R.ren i N V γ ∈ retainedSpace) {k : ℕ} (h : V ∈ Label.dim k)
    (e : k < 6 + 2*tr.size i N) : LocalAgreement R i N V :=
  fun U x γ => retained_site (tr.lattice i N).even U x (s γ)
    (R.ren_dim i N k V h γ).1 (lt_of_le_of_lt (Nat.sub_le _ _) e) (tr.a_pos N)

end ExactContacts
