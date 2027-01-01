import TargetBareDifferences.Pullback

/-! Push any collection of bond variables beyond the support of a prescribed finite collection. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

def atDepth (k : ℕ) : Edge → Edge := middle^[k]

def depthSet (k : ℕ) : Set Edge := Set.range (atDepth k)

def oddIndex (e : Edge) : ℤ := 2 * (e.1 e.2 - 1) + 1

theorem odd_ne (e : Edge) : oddIndex e ≠ 0 := by unfold oddIndex; omega

theorem three (e : Edge) : oddIndex (middle e) = 3 * oddIndex e := by
  simp only [oddIndex, middle, scaled, star_residue, Pi.add_apply, Pi.single_eq_same,
    Pi.sub_apply, Pi.one_apply]
  ring

theorem depth_triple (e : Edge) (k : ℕ) :
    oddIndex (atDepth k e) = 3^k * oddIndex e := by
  induction k with
  | zero => simp [atDepth]
  | succ k h =>
    rw [show atDepth (k+1) e = middle (atDepth k e) from Function.iterate_succ_apply' _ _ _,
      three, h, pow_succ]
    ring

theorem far (k : ℕ) (e : Edge) : k < |oddIndex (atDepth k e)| := by
  induction k with
  | zero => exact abs_pos.mpr (odd_ne e)
  | succ k ih =>
    rw [show atDepth (k+1) e = middle (atDepth k e) from Function.iterate_succ_apply' _ _ _,
      three, abs_mul]
    norm_num
    omega

theorem deep_injective (k : ℕ) : Function.Injective (atDepth k) :=
  middle_inj.iterate k

theorem deep_moved {M : Mat} (g : Frame M) (k : ℕ) (e : Edge) :
    moved g (atDepth k e) = atDepth k (moved g e) :=
  Function.Commute.iterate_right (move_middle g) k e

theorem deep_rotated {M : Mat} (g : Frame M) (k : ℕ) (e : Edge) :
    moved g e ∈ depthSet k ↔ e ∈ depthSet k := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨d,rfl⟩ := edge_onto g f
    exact ⟨d, edge_inj g ((deep_moved g k d).trans h)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_, (deep_moved g k f).symm⟩

theorem deep_axis (k : ℕ) (e : Edge) : (atDepth k e).2 = e.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show atDepth (k+1) e = middle (atDepth k e) from Function.iterate_succ_apply' _ _ _]
    exact ih

open Filter

theorem escape (e : Edge) : ∀ᶠ k : ℕ in atTop, e ∉ depthSet k := by
  filter_upwards [eventually_ge_atTop (oddIndex e).natAbs] with k hk
  rintro ⟨y,rfl⟩
  have := far k y
  rw [abs_eq_max_neg] at this
  omega

end
end TargetBareDifferences

#print axioms TargetBareDifferences.atDepth
#print axioms TargetBareDifferences.depthSet
#print axioms TargetBareDifferences.oddIndex
#print axioms TargetBareDifferences.odd_ne
#print axioms TargetBareDifferences.three
#print axioms TargetBareDifferences.depth_triple
#print axioms TargetBareDifferences.far
#print axioms TargetBareDifferences.deep_injective
#print axioms TargetBareDifferences.deep_moved
#print axioms TargetBareDifferences.deep_rotated
#print axioms TargetBareDifferences.deep_axis
#print axioms TargetBareDifferences.escape
