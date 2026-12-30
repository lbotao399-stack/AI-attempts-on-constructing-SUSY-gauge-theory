import OccupiedCover.Block

/-! Every fine anchor with projected distance at most b lies in a single native ball of radius L times b plus one whole block, with no choice of a winding lift. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n L : ℕ} [NeZero n] [NeZero L] {b : ℕ}

def corner (L n : ℕ) (o : Index) (z : Site n) : Site (L*n) :=
  fun i => ((L:ℤ)*((z i).val:ℤ)-o i : ℤ)

omit [NeZero L] [NeZero n] in
theorem times_width {q v : ℤ} (h : (q : ZMod n) = (v : ZMod n)) (L : ℕ) :
    (((L:ℤ)*q:ℤ) : ZMod (L*n)) = (((L:ℤ)*v:ℤ) : ZMod (L*n)) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨k,?_⟩
  rw [Nat.cast_mul,← mul_sub,hk,mul_assoc]

theorem window_lift (o : Index) {z : Site n} {x : Site (L*n)}
    (e : nativeSupDist z (parent L n o x) ≤ b) :
    nativeSupDist (corner L n o z) x ≤ L * (b+1) := by
  obtain ⟨r,g,h⟩ := nativeSupSpec z (parent L n o x)
  have lp : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  let v : Index := fun i => (x i).val + o i
  let u : Index := fun i => (z i).val + r i
  refine distance_le (r := fun i => (L:ℤ)*r i + v i % L) ?_ ?_
  · ext i
    have t : ((u i:ℤ) : ZMod n) = ((v i / L : ℤ) : ZMod n) := by
      simpa [torusShift,u,v,parent] using congrFun g i
    have eq := times_width t L
    have eg : (L:ℤ)*(u i) - o i + v i % L =
        ((L:ℤ)*(z i).val - o i) + ((L:ℤ)*r i + v i % L) := by
      unfold u
      ring
    simp only [torusShift,corner]
    rw [← Int.cast_add, ← eg,Int.cast_add,Int.cast_sub,eq]
    rw [← Int.cast_sub, ← Int.cast_add,
      show (L:ℤ)*(v i / L) - o i + v i % L = (x i).val by
        have v0 := Int.emod_add_mul_ediv (v i) L
        have v1 : v i = (x i).val + o i := rfl
        omega]
    simp
  · intro i
    have a := abs_le.mp ((h i).trans (Int.ofNat_le.mpr e))
    have m := Int.emod_lt_of_pos (v i) lp
    have u := Int.emod_nonneg (v i) lp.ne'
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,abs_le]
    constructor <;> nlinarith

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.corner
#print axioms XuGap.OccupiedCover.times_width
#print axioms XuGap.OccupiedCover.window_lift
