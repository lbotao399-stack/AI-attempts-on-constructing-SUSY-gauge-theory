import Recovered.Chord

/-! A nonnegative partition with each piece supported strictly away from contact. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}


def mask (k : ℕ) : C(PairBox,ℝ) :=
  ⟨fun x => max 0 (min 1 ((k:ℝ)*chord x-1)),
    continuous_const.max (continuous_const.min
      ((continuous_const.mul chord.continuous).sub continuous_const))⟩

theorem mask_zero : mask 0 = 0 := by ext x; norm_num [mask]

theorem mask_bounds (k : ℕ) (x : PairBox) : 0 ≤ mask k x ∧ mask k x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem mask_mono (e : k ≤ l) (x : PairBox) : mask k x ≤ mask l x :=
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (chord_pos _)) _))

theorem mask_one {x : PairBox} (e : 2 ≤ (k:ℝ)*chord x) : mask k x = 1 := by
  simp only [mask,ContinuousMap.coe_mk,min_eq_left (show 1 ≤ (k:ℝ)*chord x-1 by linarith),
    max_eq_right zero_le_one]

theorem mask_away {x : PairBox} (h : mask k x ≠ 0) : 1 < (k:ℝ)*chord x := by
  by_contra! v
  exact h (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr v)))

def shell (k : ℕ) := mask (k+1)-mask k

theorem shell_pos (k : ℕ) : 0 ≤ shell k :=
  fun x => sub_nonneg.mpr (mask_mono (Nat.le_succ _) x)

theorem shell_symm (k : ℕ) (x : PairBox) : shell k x.swap = shell k x := by
  simp only [shell,mask,ContinuousMap.sub_apply,ContinuousMap.coe_mk,chord_symm]

theorem shell_sum (k : ℕ) : ∑ i ∈ Finset.range k, shell i = mask k := by
  simp only [shell,Finset.sum_range_sub,mask_zero,sub_zero]

theorem shell_away {x : PairBox} (e : shell k x ≠ 0) : 1 < ((k+1:ℕ):ℝ)*chord x := by
  apply mask_away
  intro q
  have g := (mask_mono (Nat.le_succ k) x).trans_eq q
  exact e (sub_eq_zero.mpr (q.trans (le_antisymm g (mask_bounds _ _).1).symm))

theorem shell_inside (k : ℕ) : shell k * mask (2*(k+1)) = shell k := by
  ext x
  rw [ContinuousMap.mul_apply]
  by_cases e : shell k x = 0
  · rw [e,zero_mul]
  rw [mask_one (by push_cast; have z := shell_away e; push_cast at z; linarith),mul_one]

#print axioms XuGap.MagneticGrid.Recovered.mask
#print axioms XuGap.MagneticGrid.Recovered.mask_zero
#print axioms XuGap.MagneticGrid.Recovered.mask_bounds
#print axioms XuGap.MagneticGrid.Recovered.mask_mono
#print axioms XuGap.MagneticGrid.Recovered.mask_one
#print axioms XuGap.MagneticGrid.Recovered.mask_away
#print axioms XuGap.MagneticGrid.Recovered.shell
#print axioms XuGap.MagneticGrid.Recovered.shell_pos
#print axioms XuGap.MagneticGrid.Recovered.shell_symm
#print axioms XuGap.MagneticGrid.Recovered.shell_sum
#print axioms XuGap.MagneticGrid.Recovered.shell_away
#print axioms XuGap.MagneticGrid.Recovered.shell_inside

end XuGap.MagneticGrid.Recovered
end
