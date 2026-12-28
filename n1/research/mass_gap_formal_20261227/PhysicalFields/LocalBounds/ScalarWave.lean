import LocalBounds.ScalarAction
import LocalBounds.OddDivided

/-!
# A single graded variation on the translated scalar derivative

The integral transform preserves the ordered products with each
bounded charge separately. This keeps the plus sign on the odd input.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H


open Displace.Terms

theorem Compose.tested_sum (m : Motion s) (e : ℝ) (f : CompactTransfer)
    (R : Op H) (comm : ∀ x, Commute ((m.tr e).L x) R ∧ Commute ((m.tr e).R x) R) (X : Op H) :
    operatorTest m e f (R * X + X * R) =
      R * operatorTest m e f X + operatorTest m e f X * R := by
  let B := ContinuousLinearMap.mul ℂ (Op H) R + (ContinuousLinearMap.mul ℂ (Op H)).flip R
  have b (Y : Op H) : B Y = R * Y + Y * R := rfl
  have eq (x : Spacetime) : (m.tr e).orbit (R * X + X * R) x = B ((m.tr e).orbit X x) := by
    rw [b,Translations.orbit,Translations.orbit,mul_add,add_mul]
    obtain ⟨hl,hr⟩ := comm x
    rw [← mul_assoc _ R X,hl.eq,mul_assoc R,mul_assoc R]
    simp only [mul_assoc,hr.eq]
  rw [tested_block,tested_block,← b ((operatorOrbit m).read e f X),← post_read B (operatorOrbit m)]
  change offsetRead _ _ _ = offsetRead _ _ _
  unfold offsetRead
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun y => inverseKernel f.test x • y) (eq _)

theorem Compose.tested_direction (g : Generators m) (he : 0 < e) (z : Z)
    (f : CompactTransfer) (X : Op H) :
    partialSum g he.le (rayWeights z) (operatorTest m e f X) =
      operatorTest m e f (partialSum g he.le (rayWeights z) X) := by
  unfold partialSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,tested_bracket m e f _ (momentum_motion g he i)]

theorem Compose.sum_test (q : Charges g F.grade) (he : 0 < e) (z : Z)
    (f : CompactTransfer) (X : Op H) :
    operatorTest m e f (dottedSum q he.le z X) =
      dottedSum q he.le z (operatorTest m e f X) := by
  unfold dottedSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,tested_sum m e f _ (bar_motion q he i)]

def Compose.sumCost (z : Z) : ℝ := 4 * ∑ i, ‖dottedWeights z i‖

theorem Compose.sum_cost (q : Charges g F.grade) (he : 0 ≤ e) (z : Z) (X : Op H) :
    ‖dottedSum q he z X‖ ≤ sumCost z * Real.sqrt e * ‖X‖ := by
  rw [sumCost,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := (q.physical.op_norm q.cut he i).2
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))))
    (norm_nonneg _)).trans_eq ?_
  ring

theorem Compose.scalar_test_bound (loc : F.Local g q.positive hookTests)
    (p : Packet) (he : 0 < e) (hz : det z (perp z) = 1) {i j : Λ}
    (hs : ∀ f, (F.read g q.positive hookTests i f).act = scalarTest M encode v f)
    (ha : ∀ f, (F.read g q.positive hookTests j f).act = nullField (M.fz (encode f)) z)
    (d : CompactTransfer) :
    ‖partialSum g he.le (rayWeights z) (operatorTest m e d ((F.point i).block e))‖ ≤
      sumCost z * Real.sqrt e * ‖operatorTest m e d ((F.point j).block e)‖ := by
  rw [tested_direction g he,scalar_band loc p he hz hs ha,sum_test q he]
  exact sum_cost _ _ _ _

#print axioms XuGap.Compose.tested_sum
#print axioms XuGap.Compose.tested_direction
#print axioms XuGap.Compose.sum_test
#print axioms XuGap.Compose.sum_cost
#print axioms XuGap.Compose.scalar_test_bound
end XuGap
