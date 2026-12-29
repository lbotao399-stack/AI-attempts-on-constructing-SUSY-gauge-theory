import D4Bridge.ShearPass

/-! Products of upper and lower shears give every determinant-one target, including the zero pivot case. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action)

theorem upper_pass (z : ℂ) : rightPass B (B.matrix (upperLift B z)) := by
  apply shear_pass B (B.proper _)
  rw [upper_matrix,upper_first,upper_second]
  norm_num [spinUnit,Pi.single_apply]

theorem lower_pass (z : ℂ) : rightPass B (B.matrix (lowerLift B z)) := by
  apply shear_pass B (B.proper _)
  rw [lower_left,lower_right]
  norm_num [spinUnit,Pi.single_apply]

theorem weyl_pass : rightPass B (B.matrix (weylLift B)) := by
  have e : B.matrix (weylLift B) =
      B.matrix (upperLift B (-1)) * B.matrix (lowerLift B 1) *
        B.matrix (upperLift B (-1)) := by
    apply columns_ext
    intro i
    fin_cases i
    · change B.matrix _ (spinUnit 0) = _
      rw [weyl_left,upper_matrix]
      change _ = upperSpin _ (B.matrix _ (upperSpin _ (spinUnit 0)))
      rw [upper_first,lower_left,map_add,map_smul,upper_first,upper_second]
      module
    · change B.matrix _ (spinUnit 1) = _
      rw [weyl_right,upper_matrix]
      change _ = upperSpin _ (B.matrix _ (upperSpin _ (spinUnit 1)))
      rw [upper_second,map_add,map_smul,lower_left,lower_right,map_add,map_smul,
        map_add,map_smul,upper_first,upper_second]
      module
  rw [e]
  exact rightPass.mul B (rightPass.mul B (upper_pass B _) (lower_pass B _)) (upper_pass B _)

theorem group_pass (g : Λ) : rightPass B (B.matrix g) := by
  have pivot (k : Λ) (hk : B.matrix k (spinUnit 0) 0 ≠ 0) : rightPass B (B.matrix k) := by
    rw [← pivot_matrix B k rfl rfl rfl hk]
    simp only [pivotProduct,rootDiagonal,map_mul]
    exact rightPass.mul B (rightPass.mul B (lower_pass B _)
      (rightPass.mul B (rightPass.mul B (rightPass.mul B (upper_pass B _)
        (lower_pass B _)) (upper_pass B _)) (weyl_pass B))) (upper_pass B _)
  by_cases h : B.matrix g (spinUnit 0) 0 = 0
  · have k : B.matrix ((weylLift B)⁻¹*g) (spinUnit 0) 0 ≠ 0 := by
      rw [move_pivot_second]
      intro e
      have eq := B.proper g
      simp [unitSpin,h,e] at eq
    have p := rightPass.mul B (weyl_pass B) (pivot _ k)
    rwa [← map_mul,mul_inv_cancel_left] at p
  · exact pivot _ h

theorem all_pass {M : Module.End ℂ WeylPair} (h : unitSpin M) : rightPass B M := by
  obtain ⟨g,rfl⟩ := B.full M h
  exact group_pass B g

#print axioms XuGap.NativeSchwartz.upper_pass
#print axioms XuGap.NativeSchwartz.lower_pass
#print axioms XuGap.NativeSchwartz.weyl_pass
#print axioms XuGap.NativeSchwartz.group_pass
#print axioms XuGap.NativeSchwartz.all_pass
end XuGap.NativeSchwartz
