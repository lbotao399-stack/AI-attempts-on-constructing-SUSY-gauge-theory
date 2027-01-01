import SeaDisk.RateBarrier

/-! If the squared mass increment dominates a power strictly below a⁴ in exponent, the partition ratio beats every fixed power of the cutoff. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {x y : Site n}
open XuGap.OriginalMeasure LatticeGap MeasureTheory
variable {tr : Trajectory} {i N k : ℕ} {s : ℝ}
open scoped ComplexOrder
open XuGap.ActualU2GaugeMass
variable {M S : ℕ → ℝ} {ε C : ℝ}

theorem faster (tr : Trajectory) (i k : ℕ) (e : 0 < ε) (c : 0 < C) :
    ∀ᶠ N in atTop, ∀ s m : ℝ, 0 ≤ s → s ≤ m → m ≤ 1 →
      C * tr.a N ^ 4 ≤ (m^2-s^2) * tr.a N ^ ε →
      scale tr N ^ k * partitionSize tr i N s < partitionSize tr i N m := by
  have t : 0 < 6/199 * tr.side i^4 * C := by have := side_strict tr i; positivity
  filter_upwards [boxes tr i,(fraction_small tr k e).eventually (gt_mem_nhds t)]
    with N hn h
  intro s m p q b g
  by_contra! r
  have a := tr.a_pos N
  have w := mul_le_mul_of_nonneg_right (mass_barrier hn p q b r)
    (Real.rpow_nonneg a.le ε)
  have y := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 6/199 * tr.side i^4)
  linarith only [w,y,mul_lt_mul_of_pos_left h (pow_pos a 4)]

theorem physical_fast (tr : Trajectory) (i k : ℕ) :
    ∀ᶠ N in atTop, ∀ ρ : ℝ, 0 ≤ ρ → tr.a N * ρ ≤ 1 → tr.a N ≤ ρ^2 →
      scale tr N ^ k * partitionSize tr i N 0 < partitionSize tr i N (tr.a N*ρ) := by
  filter_upwards [faster tr i k (zero_lt_one : (0:ℝ)<1) (zero_lt_one : (0:ℝ)<1)] with N h
  intro ρ p b q
  have a := tr.a_pos N
  apply h 0 _ le_rfl (mul_nonneg a.le p) b
  rw [Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left q (pow_nonneg a.le 3)]

theorem fast_power (tr : Trajectory) (i k : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ m : ℝ, 0 < m → m ≤ 1 → tr.a N ^ (2-ε) ≤ m →
      scale tr N ^ k * partitionSize tr i N 0 < partitionSize tr i N m := by
  filter_upwards [faster tr i k (show 0 < ε*2 by positivity)
    (zero_lt_one : (0:ℝ)<1)] with N h
  intro m p b q
  have a := tr.a_pos N
  apply h 0 m le_rfl p.le b
  rw [one_mul,zero_pow (by decide),sub_zero]
  have g := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg a.le (2-ε)) q 2)
    (Real.rpow_nonneg a.le (ε*2))
  rw [← Real.rpow_mul_natCast a.le,← Real.rpow_add a,
    show (2-ε)*(↑(2:ℕ):ℝ)+ε*2 = ↑(4:ℕ) by push_cast; ring,
    Real.rpow_natCast] at g
  exact g

#print axioms SeaDisk.faster
#print axioms SeaDisk.physical_fast
#print axioms SeaDisk.fast_power

end SeaDisk
end
