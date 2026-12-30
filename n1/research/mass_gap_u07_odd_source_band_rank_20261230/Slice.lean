import ParityRank.Chirality
import ParityRank.Radii
import ParityRank.Factor

/-! Actual whole bare-height projectors and the inverse supported strictly below the threshold. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n] {β m u v : ℝ} {U : Config n}
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)

def masks (U : Config n) (f : ℝ → ℝ) :=
  PairObserver.diagonal (native U) (f ∘ level U)

theorem slice_energy (U : Config n) (i : Bands U) :
    (native U).P i * (1-inverseEnergy U) =
      ((1-(level U i)^2 : ℝ) : ℂ) • (native U).P i := by
  change heightProjection U i.val * (1-inverseEnergy U) =
    ((1-i.val^2:ℝ):ℂ) • heightProjection U i.val
  have h : Commute (heightProjection U i.val) (inverseEnergy U) :=
    energyMask_commutes U _ _ (Commute.refl _)
  rw [Matrix.mul_sub,Matrix.mul_one,h.eq,height_energy,Complex.ofReal_sub,
    Complex.ofReal_one,sub_smul,one_smul]

include ha

theorem support_metric (hu : u ≤ 1/2) :
    masks U (reciprocal u) * (1-overlap U) * (1-(overlap U)ᴴ) = masks U (inside u) := by
  rw [Matrix.mul_assoc,metric ha]
  simp only [masks,PairObserver.diagonal,Matrix.sum_mul,Function.comp_apply,
    Matrix.smul_mul,slice_energy,smul_smul,← Complex.ofReal_mul,
    reciprocal_value (fine_height U _) hu]

theorem small_kinetic (hu : u ≤ 1/2) (hp : 0 ≤ u) :
    ‖kinetic (masks U (reciprocal u)) (overlap U)‖ ≤ 2*u := by
  have h := (circle _ (fine_circle ha)).2
  rw [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_sub,Matrix.conjTranspose_one] at h
  rw [kinetic,norm_neg]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    (multiply_small (native U) (actual_kinetic U) (fun i => fine_commute ha i.val)
      (fine_height U) hu hp))

theorem mask_chir (f : ℝ → ℝ) : masks U f * chir = chir * masks U f :=
  multiplier (native U) (chir (n:=n)) (fun i =>
    (energyMask_commutes U (fun x => decide (x = i.val^2)) chir
      (energy_chir_commutes β U ha)).eq) (f ∘ level U)

#print axioms ParityRank.masks
#print axioms ParityRank.slice_energy
#print axioms ParityRank.support_metric
#print axioms ParityRank.small_kinetic
#print axioms ParityRank.mask_chir

end ParityRank
end
