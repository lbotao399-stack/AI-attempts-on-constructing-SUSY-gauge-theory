import OccupiedCover.Torus

/-! Project to whole cells with any translated origin, including the centered block. A fine displacement bounded by b times the width projects to at most b steps even through the last cell. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n L : ℕ} [NeZero n] [NeZero L] {b : ℕ}

def parent (L n : ℕ) [NeZero L] [NeZero n] (o : Index) (x : Site (L*n)) : Site n :=
  fun i => (((((x i).val:ℤ) + o i) / (L:ℤ)) : ZMod n)

omit [NeZero n] in
theorem quotient_mod {a b : ℤ} (e : (a : ZMod (L*n)) = (b : ZMod (L*n))) :
    ((a / (L:ℤ) : ℤ) : ZMod n) = ((b / (L:ℤ) : ℤ) : ZMod n) := by
  obtain ⟨t,eq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mp e
  rw [Nat.cast_mul] at eq
  rw [show b = a+(L:ℤ)*(n*t) by linarith only [eq], Int.add_mul_ediv_left _ _ (by exact_mod_cast NeZero.ne L)]
  simp

theorem quotient_distance (a r : ℤ) (e : |r| ≤ ((b*L:ℕ):ℤ)) :
    |(a+r)/(L:ℤ)-a/(L:ℤ)| ≤ b := by
  have p : 0 < (L:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [Nat.cast_mul,abs_le] at e
  have v := Int.ediv_le_ediv p (show a+r ≤ a+(L:ℤ)*b by linarith only [e.2])
  have w := Int.ediv_le_ediv p (show a+(L:ℤ)*(-(b:ℤ)) ≤ a+r by linarith only [e.1])
  rw [Int.add_mul_ediv_left _ _ p.ne'] at v w
  rw [abs_le]
  omega

theorem parent_distance (o : Index) {x y : Site (L*n)}
    (h : nativeSupDist x y ≤ b*L) :
    nativeSupDist (parent L n o x) (parent L n o y) ≤ b := by
  obtain ⟨r,e,hr⟩ := nativeSupSpec x y
  let v : Index := fun i => (x i).val + o i
  refine distance_le (r := fun i => (v i + r i)/(L:ℤ)-v i/(L:ℤ)) ?_
    (fun i => quotient_distance _ _ ((hr i).trans (Int.ofNat_le.mpr h)))
  ext i
  change ((v i/(L:ℤ) : ℤ) : ZMod n) + _ = _
  rw [Int.cast_sub,add_sub_cancel]
  apply quotient_mod
  rw [← e]
  simp [torusShift,v,add_right_comm]

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.parent
#print axioms XuGap.OccupiedCover.quotient_mod
#print axioms XuGap.OccupiedCover.quotient_distance
#print axioms XuGap.OccupiedCover.parent_distance
