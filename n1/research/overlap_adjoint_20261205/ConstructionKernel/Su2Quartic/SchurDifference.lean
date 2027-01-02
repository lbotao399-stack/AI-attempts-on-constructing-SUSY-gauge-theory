import Su2Quartic.Inverse

/-! Both averaging matrices and the physical inverse in the exact retained Schur form. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open XuGap.Su2Construction.Network
open XuGap.Su2Construction.Weighted
variable {β m M t : ℝ} {d : Window}

variable [NeZero n] {U W : Config (n*3)} {f g : Site (n*3) → ℝ}

def schurCost (s m : ℝ) :=
  3 * (1600000000 * liftDifference s m + 80000 * transportCost s)

theorem schurCost_nonneg (s m : ℝ) : 0 ≤ schurCost s m := by
  unfold schurCost liftDifference massCost transportCost
  positivity

theorem change_left (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (hf : Slope (2*d.rate) f) (hg : Slope (2*d.rate) g) :
    ‖Weighted.weight (slots (coarse f)) (slots g)
      (average U * (Fine.lifted U m)⁻¹ - average W * (Fine.lifted W m)⁻¹)‖ ≤
    (800000000 * liftDifference (2*d.rate) m + 20000 * transportCost (2*d.rate)) *
      change f g (actual U) (actual W) := by
  have ht : 0 ≤ 2*d.rate := by linarith [d.rate_pos]
  have hu := hd.tilt.trans ((width_small (hm.trans hM)).trans (by norm_num : (1:ℝ)/32768 ≤ 1/16384))
  have h₁ := (average_bound U ht hu hf).1
  have h₂ := inverse_left hW hm hM ht hd.tilt hg (Fine.lifted W m) (by simp)
  apply (change_product_norm _ (slots f) (slots g) _ _ _ _ _).trans
  apply (add_le_add
    (mul_le_mul h₁ (change_inverse hU hW hm hM hd hf hg) (norm_nonneg _) (by norm_num))
    (mul_le_mul (change_average ht hu hf hg U W) h₂ (norm_nonneg _)
      (mul_nonneg (by positivity) (change_nonneg _ _ _ _)))).trans_eq
  unfold transportCost
  ring

theorem reduced_change (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (hf : Slope (2*d.rate) f) (hg : Slope (2*d.rate) g) :
    ‖Weighted.weight (slots (coarse f)) (slots (coarse g))
      (reduced (majoranaMatrix U m) (mean U) - reduced (majoranaMatrix W m) (mean W))‖ ≤
      schurCost (2*d.rate) m * change f g (actual U) (actual W) := by
  have ht : 0 ≤ 2*d.rate := by linarith [d.rate_pos]
  have hu := hd.tilt.trans ((width_small (hm.trans hM)).trans (by norm_num : (1:ℝ)/32768 ≤ 1/16384))
  have h₁ : ‖Weighted.weight (slots (coarse f)) (slots f)
      (average U * (Fine.lifted U m)⁻¹)‖ ≤ 40000 := by
    rw [Weighted.compose _ (slots f)]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (average_bound U ht hu hf).1
      (inverse_left hU hm hM ht hd.tilt hf _ (by simp)) (norm_nonneg _) (by norm_num)).trans_eq
        (by norm_num))
  have h₂ := (average_bound W ht hu hg).2
  have h₃ := change_left hU hW hm hM hd hf hg
  have h₄ : ‖Weighted.weight (slots (coarse f)) (slots (coarse f)) (precision n)‖ = 3 := by
    rw [precision,map_smul,norm_smul,show Weighted.weight (slots (coarse f)) (slots (coarse f))
      (charge (n:=n)) = charge from Weighted.spin _ _,charge_norm,mul_one]
    norm_num
  rw [reduced_physical hU hm,reduced_physical hW hm,← Matrix.mul_sub,sub_sub_sub_cancel_left,
    Weighted.compose _ (slots (coarse f)),schurCost,mul_assoc (3:ℝ)]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [h₄,map_sub,norm_sub_rev,← map_sub]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (change_product_norm _ (slots f) (slots g) _ _ _ _ _).trans
  apply (add_le_add
    (mul_le_mul h₁ (change_back ht hu hf hg U W) (norm_nonneg _) (by norm_num))
    (mul_le_mul h₃ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₃))).trans_eq
  unfold transportCost
  ring

end XuGap.Su2Construction.Quartic
end
