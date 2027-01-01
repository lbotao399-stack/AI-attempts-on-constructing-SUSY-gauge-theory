import TargetMagneticSupport.Open

/-! The zero bare mass magnetic partition at any finite size and any real coupling. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {N : ℕ+} {c : SU2 → ℝ}

theorem origin (N : ℕ+) (hc : IsCutoff c) : 0 < partitionP N c 0 := by
  have e := flux N hc 0
  rw [Z,tilt_real] at e
  simp only [zero_mul, Real.exp_zero,one_mul,Complex.ofReal_inj] at e
  rw [← e,integral_pos_iff_support_of_nonneg (amplitude_nonneg true hc)
    (amplitude_integrable N true hc)]
  exact support_pos N hc

theorem strict (N : ℕ+) (hc : IsCutoff c) (β : ℝ) : 0 < partitionP N c β :=
  magnetic_all N hc (origin N hc) β

theorem strip_ne (N : ℕ+) (hc : IsCutoff c) (z : ℂ)
    (t : |z.im| * width (N*2) < Real.pi / 2) : Z true N c z ≠ 0 :=
  magnetic_strip N hc (origin N hc) z t

theorem unnormalised (N : ℕ+) (hc : IsCutoff c) (β : ℝ) : twistedIntegral N β c ≠ 0 := by
  have t := original true N hc β
  rw [flux N hc] at t
  exact t.trans_ne (mul_ne_zero (Complex.ofReal_ne_zero.mpr (strict N hc β).ne') mass_ne)

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.origin
#print axioms TargetMagneticSupport.strict
#print axioms TargetMagneticSupport.strip_ne
#print axioms TargetMagneticSupport.unnormalised
