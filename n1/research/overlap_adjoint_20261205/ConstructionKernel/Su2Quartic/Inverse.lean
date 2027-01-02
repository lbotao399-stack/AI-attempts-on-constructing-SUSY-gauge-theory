import Su2Quartic.Difference

/-! Finite differences of the transported projector, lifted matrix and lifted inverse on two independent support points. -/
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

def transportCost (s : ℝ) := Real.exp (16*s) * 4096

def liftDifference (s m : ℝ) := massCost s m + 4 * transportCost s

theorem change_projection (ht : 0 ≤ t) (hu : t ≤ 1/16384) (hf : Slope t f) (hg : Slope t g)
    (U W : Config (n*3)) :
    ‖Weighted.weight (slots f) (slots g)
      ((average U)ᴴ * average U - (average W)ᴴ * average W)‖ ≤
      4 * transportCost t * change f g (actual U) (actual W) := by
  rw [average_transpose,average_transpose]
  apply (change_product_norm _ (slots (coarse f)) (slots (coarse g)) _ _ _ _ _).trans
  have h₁ := (average_bound U ht hu hf).2
  have h₂ := (average_bound W ht hu hg).1
  apply (add_le_add (mul_le_mul h₁ (change_average ht hu hf hg U W) (norm_nonneg _) (by norm_num))
    (mul_le_mul (change_back ht hu hf hg U W) h₂ (norm_nonneg _)
      (mul_nonneg (by positivity) (change_nonneg _ _ _ _)))).trans_eq
  unfold transportCost
  ring

theorem change_lift (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (m : ℝ) (hu : 2*d.rate ≤ 1/16384) (hf : Slope (2*d.rate) f) (hg : Slope (2*d.rate) g) :
    ‖Weighted.weight (slots f) (slots g) (Fine.lifted U m - Fine.lifted W m)‖ ≤
      liftDifference (2*d.rate) m * change f g (actual U) (actual W) := by
  rw [Fine.lifted,Fine.lifted,add_sub_add_comm,map_add,liftDifference,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (change_massive hU hW m hu hf hg)
    (change_projection (by linarith [d.rate_pos]) hu hf hg _ _))

theorem change_inverse (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (hf : Slope (2*d.rate) f) (hg : Slope (2*d.rate) g) :
    ‖Weighted.weight (slots f) (slots g) ((Fine.lifted U m)⁻¹ - (Fine.lifted W m)⁻¹)‖ ≤
      400000000 * liftDifference (2*d.rate) m * change f g (actual U) (actual W) := by
  have ht : 0 ≤ 2*d.rate := by linarith [d.rate_pos]
  have hu := hd.tilt.trans ((width_small (hm.trans hM)).trans (by norm_num : (1:ℝ)/32768 ≤ 1/16384))
  have h := inverse_comparison (slots f) (slots g) (Fine.lifted U m) (Fine.lifted W m)
    (all_admitted hU hm _ (by simp)).1 (all_admitted hW hm _ (by simp)).1
    (inverse_left hU hm hM ht hd.tilt hf _ (by simp)) (inverse_left hW hm hM ht hd.tilt hg _ (by simp))
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (change_lift hU hW m hu hf hg) (by norm_num))

end XuGap.Su2Construction.Quartic
end
