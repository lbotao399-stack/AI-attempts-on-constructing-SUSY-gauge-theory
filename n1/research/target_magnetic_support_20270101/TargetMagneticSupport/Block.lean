import TargetMagneticSupport.Seam

/-! The odd fine site never starts on a seam. The second link meets it at the last coarse coordinate, including at size one. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

theorem odd (x : Lattice N) (i : Fin 4) : fineSite x i ≠ 0 := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have e := (x i).val_lt
  rw [ne_eq,fineSite,ZMod.natCast_eq_zero_iff]
  intro a
  have : (N*2 : ℕ+).val ≤ 2 * (x i).val + 1 := Nat.le_of_dvd (by omega) a
  change N.val * 2 ≤ _ at this
  omega

theorem last (x : Lattice N) (i : Fin 4) :
    (fineSite x + unitStep i : Paper.Lattice (N*2)) i = 0 ↔ x i = -1 := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  rw [Pi.add_apply,step_self,fineSite,← Nat.cast_add_one,ZMod.natCast_eq_zero_iff]
  change N.val * 2 ∣ 2 * (x i).val + 1 + 1 ↔ _
  rw [show 2 * (x i).val + 1 + 1 = ((x i).val + 1) * 2 by omega,
    Nat.mul_dvd_mul_iff_right (by decide : 0 < 2), ← ZMod.natCast_eq_zero_iff,
    Nat.cast_add_one, ZMod.natCast_zmod_val]
  exact eq_neg_iff_add_eq_zero.symm

theorem blocked (N : ℕ+) : fermionLinks (sample N) = seamAt (fun _ => -1) := by
  funext ⟨x,i⟩
  simp only [fermionLinks,sample,seamAt,Pi.zero_apply,if_neg (odd x i),one_mul,last]

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.odd
#print axioms TargetMagneticSupport.last
#print axioms TargetMagneticSupport.blocked
