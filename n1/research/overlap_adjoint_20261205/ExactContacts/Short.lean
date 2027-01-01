import ExactContacts.Resolution
import ExactContacts.KernelSymmetry
import SectorGap.JetSmall

/-!
# The unrestricted range of the inverse

The order of the derivatives matters already for two directions.
Odd returns, including odd counts on just one axis, cost nothing.
The common-block condition is needed only on the other pairs.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag.Ordered SectorGap.LocalOrder
namespace ExactContacts

theorem length_counts (d : Blocks.Dirs) :
    d.length = d.count 0 + d.count 1 + d.count 2 + d.count 3 := by
  induction d with
  | nil => rfl
  | cons μ d ih => fin_cases μ <;> simp [List.count_cons] <;> omega

theorem odd_count {d f : Blocks.Dirs} (h : Odd (d.length + f.length)) :
    ∃ μ, Odd (d.count μ + f.count μ) := by
  by_contra! a
  rw [length_counts d,length_counts f,Nat.odd_iff] at h
  simp only [Nat.odd_iff] at a
  have := a 0
  have := a 1
  have := a 2
  have := a 3
  omega

def regular (n : ℕ) : Letter → Letter → Prop
  | .gluino d α, .gluino f β =>
    chargeSpin α β = 0 ∨ (∃ μ, Odd (d.count μ + f.count μ)) ∨
      (Blocks.Common d f ∧ d.length + f.length < n)
  | _, _ => True

variable {n : ℕ} [NeZero n]

theorem regular_match (he : Even n) (U : Config n) (x : Site n) {p q : Factor}
    (h : regular n p.1 q.1) : pairAt U x p q = Wick.pairing p q := by
  rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;>
    try exact matching U x (by trivial)
  rcases h with e|⟨μ,e⟩|k
  · simp [pairAt,kernel_entry,Wick.pairing,Wick.metric,e]
  · simp [pairAt,kernel_axis_odd he U d f μ e,Wick.pairing,Wick.metric,zero_axis d f μ e]
  exact matching U x k

omit [NeZero n] in
theorem regular_small (hn : 4 ≤ n) (p q : Factor) (u : p.1.weight + q.1.weight ≤ 13) :
    regular n p.1 q.1 := by
  rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;> try exact trivial
  simp only [Letter.weight] at u
  right
  by_cases h : d.length + f.length ≤ 2
  · exact Or.inr ⟨Jets.short_pair d f h,by omega⟩
  exact Or.inl (odd_count (by rw [Nat.odd_iff]; omega))

omit [NeZero n] in
theorem regular_word (hn : 4 ≤ n) {l : List Factor} (w : wordWeight l ≤ 13) :
    l.Pairwise (fun p q => regular n p.1 q.1) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    change p.1.weight + wordWeight l ≤ 13 at w
    exact List.pairwise_cons.mpr ⟨fun q h => regular_small hn p q
      (le_trans (Nat.add_le_add_left (Wick.letter_bound h) _) w),ih (by omega)⟩

theorem regular_zero (he : Even n) (U : Config n) (x : Site n) {l : List Factor}
    (h : l.Pairwise (fun p q => regular n p.1 q.1)) : remainder U x (word l) = 0 := by
  rw [remainder_apply,sub_eq_zero]
  exact wick_agree (site_supported U x) pairing_supported
    (List.Pairwise.imp (fun {_ _} d => regular_match he U x d) h)

theorem short_zero (hn : 4 ≤ n) (he : Even n) (U : Config n) (x : Site n)
    {k : ℕ} (b : k ≤ 13) {P : Raw} (h : P ∈ rawDim k) :
    remainder U x P = 0 := by
  refine Submodule.span_induction (p := fun Q _ => remainder U x Q = 0) ?_ (map_zero _) ?_ ?_ h
  · rintro _ ⟨l,_,e,rfl⟩
    exact regular_zero he U x (regular_word hn (e.trans b))
  · intro A B _ _ u v; rw [map_add,u,v,zero_add]
  · intro c A _ u; rw [map_smul,u,smul_zero]

theorem scale_dim {a : ℝ} (ha : 0 < a) (s : ℝ) {k : ℕ} {P : Raw} (h : P ∈ rawDim k) :
    Wick.scaleBy a s P ∈ rawDim k := by
  refine Submodule.span_induction (p := fun Q _ => Wick.scaleBy a s Q ∈ rawDim k) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨l,t,e,rfl⟩
    rw [Wick.scaleBy_word ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,t,e,rfl⟩)
  · change Wick.scaleBy a s 0 ∈ rawDim k
    rw [map_zero]; exact zero_mem _
  · intro A B _ _ u v; rw [map_add]; exact add_mem u v
  · intro c A _ u; rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem short_site (hn : 4 ≤ n) (he : Even n) {a : ℝ} (ha : 0 < a) (U : Config n) (x : Site n)
    {k : ℕ} (b : k ≤ 13) {P : Raw} (h : P ∈ rawDim k) :
    order (polyAt a U x P) = polyAt a U x (plainAt a P) + unitAt a P • (1 : Obs n) := by
  rw [site_formula ha,short_zero hn he U x b (scale_dim ha _ h),map_zero,add_zero]

end ExactContacts
