import MagneticVacuum.Power
import MagneticVacuum.Commute

/-! A flat magnetic difference can have kernel. The four differences have trivial common kernel. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem power_fixed (T : Op n) (hT : T * star T = 1) (v : Slot n → ℂ)
    (h : ((1 / 2 : ℂ) • (T - star T)) *ᵥ v = 0) (k : ℕ) :
    T ^ (2 * k) *ᵥ v = v := by
  have he : T *ᵥ v = star T *ᵥ v := by
    rw [Matrix.smul_mulVec, smul_eq_zero, Matrix.sub_mulVec, sub_eq_zero] at h
    exact h.resolve_left (by norm_num)
  have hh : (T ^ 2) *ᵥ v = v := by
    rw [pow_two, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ← Matrix.mulVec_mulVec, hh, ih]

theorem common_kernel (g : Geometry) (v : Slot g.n → ℂ)
    (h : ∀ μ, (flat g.n).diff μ *ᵥ v = 0) : v = 0 := by
  have hn : 1 < g.n := by have := g.lower; omega
  obtain ⟨k,hk⟩ := g.even
  funext j
  obtain ⟨x,s,a⟩ := j
  have hc := power_fixed ((flat g.n).T (axis a)) ((flat g.n).shiftR (axis a)) v (h (axis a)) k
  rw [show 2*k = g.n by omega] at hc
  have he := anti_cycle hn a s x v
  change ((flat g.n).T (axis a) ^ g.n *ᵥ v) (x,s,a) = _ at he
  rw [hc] at he
  exact CharZero.eq_neg_self_iff.mp he

end MagneticVacuum

#print axioms MagneticVacuum.power_fixed
#print axioms MagneticVacuum.common_kernel
