import Paper.GaugeDecay
import Paper.Support

/-! # Locality in fine gauge links

Distance on either torus is the maximum of the periodic coordinate
distances. The embedding of the gluino lattice doubles it exactly. -/
namespace Paper
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

private lemma twice {n : ℕ} [NeZero n] (x y : ZMod n) :
    ((↑(2*x.val+1 : ℕ)-↑(2*y.val+1 : ℕ) : ZMod (n*2))).valMinAbs =
      2*(x-y).valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · have t : (((x.val:ℤ)-y.val : ℤ) : ZMod n) = ((x-y).valMinAbs : ZMod n) := by
      rw [ZMod.coe_valMinAbs]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp t
    have e : ((↑(2*x.val+1 : ℕ)-↑(2*y.val+1 : ℕ) : ZMod (n*2))) =
        ((2*((x.val:ℤ)-y.val) : ℤ) : ZMod (n*2)) := by push_cast; ring
    rw [e,ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨k,?_⟩
    push_cast
    linear_combination 2 * hk
  · obtain ⟨l,r⟩ := ZMod.valMinAbs_mem_Ioc (x-y)
    simp only [Set.mem_Ioc, Nat.cast_mul,Nat.cast_ofNat]
    constructor <;> omega

/-- The +1 offsets cancel, including across the period and at a half period. -/
theorem distance_fine (x y : Lattice N) :
    distance (fineSite x) (fineSite y) = 2 * distance x y := by
  unfold distance
  rw [Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have h := congrArg Int.natAbs (twice (x i) (y i))
  rw [Int.natAbs_mul] at h
  exact h

/-- Both links in a gluino hop are fixed when the fine radius is 2R+1. -/
theorem AgreeNear.fermion {x : Lattice N} {R : ℕ} {U V : GaugeField (N*2)}
    (h : AgreeNear (fineSite x) (2*R+1) U V) :
    AgreeNear x R (fermionLinks U) (fermionLinks V) := by
  intro y i hy
  have h₁ : distance (fineSite x) (fineSite y) ≤ 2*R := by rw [distance_fine]; omega
  have h₂ := (distance_triangle (fineSite x) (fineSite y) (fineSite y+unitStep i)).trans
    (Nat.add_le_add h₁ (distance_unit _ i))
  rw [fermionLinks,fermionLinks,h _ _ (h₁.trans (Nat.le_succ _)),h _ _ h₂]

end Paper
