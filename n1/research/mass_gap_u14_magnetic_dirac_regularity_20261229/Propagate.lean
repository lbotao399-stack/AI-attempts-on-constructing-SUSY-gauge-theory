import Regularity.Absorption
import Regularity.Inside

/-!
# A single finite Carleman parameter forces vanishing throughout the interior
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


theorem propagate {a y : Vec} {r R C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (v : Trial) (p : ∀ x, dist x a < r → v.val x = 0)
    (b : ∀ x ∈ region a R, ‖(imageD a v).val x‖^2 ≤ C * ‖v.val x‖^2)
    (hy : y ∈ region a R) : v.val y = 0 := by
  by_contra h
  obtain ⟨c,δ,hc,hd,g⟩ := gain_uniform hr v p
  obtain ⟨t,ht,z,k⟩ := large_parameter (massIn_pos hy h) hd C (form (imageD a v) (imageD a v))
  have m (x) : ‖(imageD a v).val x‖^2 ≤ C * ‖v.val x‖^2 ∨
      weight a c ((R^2+c)⁻¹) t x ≤ 1 := by
    by_cases e : x ∈ region a R
    · exact .inl (b x e)
    exact .inr (weight_out hc ht e)
  have s := absorbed a hc _ ht v hC m g
  exact (not_le_of_gt k) ((mul_le_mul_of_nonneg_left (massIn_le a R v hc ht) z.le).trans s)

#print axioms XuGap.MagneticGrid.Regularity.propagate

end XuGap.MagneticGrid.Regularity
