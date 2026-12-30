import SelectedSector.PairedOffsets

/-! Convert each actual volume in sites separately. In particular
the K extra steps have their own powers of the block ratio. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

open ActualU03GaugeReading948
variable {X U : Type*} {H : RawHistory X U}
    {B : EveryDepth} {K : ℕ} {W : ℕ → ℕ → ℂ → ℂ} {R : ℝ}


variable (O : PairedOffsets B H K R W)

def PairedOffsets.price : ℝ :=
  (O.error 0 + O.error K) * (B.P.n₀:ℝ)^4 +
    (∑ j ∈ Finset.range K, O.cost j * ((B.P.n₀:ℝ)*B.P.L₁^j)^4) /
      ((3:ℝ)^(B.l*K))^4

theorem PairedOffsets.volume (i : ℕ) :
    (O.error 0 + O.error K) * (B.P.sites (i+B.l*K) 0 : ℝ)^4 +
      (∑ j ∈ Finset.range K, O.cost j * (B.P.sites i j : ℝ)^4) =
    O.price * ((3:ℝ)^(i+B.l*K))^4 := by
  rw [price,add_mul _ (_ / _) _]
  congr 1
  · simp only [Plateaus.sites,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · rw [pow_add,mul_pow,mul_comm (((3:ℝ)^i)^4),← mul_assoc,div_mul_cancel₀ _ (by positivity),
      Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [Plateaus.sites,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

theorem exponential_transfer {z u v : ℂ} {η V : ℝ} (h : |u.re - v.re| ≤ η * V) :
    Real.exp (-η * V) * ‖Complex.exp (-v) * z‖ ≤ ‖Complex.exp (-u) * z‖ := by
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Complex.neg_re,
    ← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
    linarith only [(abs_le.mp h).2])) (norm_nonneg _)

#print axioms XuGap.SelectedSector.PairedOffsets.price
#print axioms XuGap.SelectedSector.PairedOffsets.volume
#print axioms XuGap.SelectedSector.exponential_transfer
end XuGap.SelectedSector
