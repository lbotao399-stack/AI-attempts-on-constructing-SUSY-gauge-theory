import FixedLimit
import LinearKernel

/-!
# Composition of tested physical cuts

Combine the inverse-kernel convolution with the action law before
inserting the plateau. No spectral density is required.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


theorem test_integral (m : Motion s) (e : ℝ) (f : CompactTransfer) (B : OpH) :
    operatorTest m e f B =
      ∫ x, inverseKernel f.test x • (bandAction (m.tr e)).act (coordinates ((-(2*π)) • x)) B := by
  change offsetRead (((m.tr e).orbit B) ∘ coordinates) 0 f = _
  unfold offsetRead
  simp only [add_zero]
  rfl

theorem test_cost (m : Motion s) (e : ℝ) (f : CompactTransfer) (B : OpH) :
    ‖operatorTest m e f B‖ ≤ kernelNorm f * ‖B‖ := by
  rw [test_integral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_smul,BoostCover.Motion.norm]
  rw [integral_mul_const]
  rfl

theorem test_product (m : Motion s) (e : ℝ) (f g h : CompactTransfer)
    (eq : ∀ k, h.f k = f.f k * g.f k) (B : OpH) :
    operatorTest m e f (operatorTest m e g B) = operatorTest m e h B := by
  let U := bandAction (m.tr e)
  let d := fun x : Momentum => coordinates ((-(2*π)) • x)
  have cd : Continuous d := coordinates.continuous.comp (continuous_const.smul continuous_id)
  have ca : Continuous (fun x => U.act (d x) B) := (U.cont.comp cd).clm_apply continuous_const
  let Q (y x : Momentum) := (inverseKernel f.test y * inverseKernel g.test (x-y)) • U.act (d x) B
  have cq : Continuous (Function.uncurry Q) := by
    exact (((inverseKernel f.test).continuous.comp continuous_fst).mul
      ((inverseKernel g.test).continuous.comp (continuous_snd.sub continuous_fst))).smul
        (ca.comp continuous_snd)
  have norm (y x) : ‖Q y x‖ =
      ‖inverseKernel f.test y‖ * ‖inverseKernel g.test (x-y)‖ * ‖B‖ := by
    unfold Q
    rw [norm_smul,norm_mul,U.norm]
  have each (y) : (∫ x, ‖Q y x‖) = ‖inverseKernel f.test y‖ * kernelNorm g * ‖B‖ := by
    simp_rw [norm]
    rw [integral_mul_const,integral_const_mul,integral_sub_right_eq_self
      (fun x => ‖inverseKernel g.test x‖) y]
    rfl
  have hi : Integrable (Function.uncurry Q) (volume.prod volume) := by
    rw [integrable_prod_iff cq.aestronglyMeasurable]
    refine ⟨Eventually.of_forall (fun y => ?_),?_⟩
    · have hx : Integrable (fun x => ‖inverseKernel g.test x‖) volume :=
        (inverseKernel g.test).integrable.norm
      apply Integrable.mono' (((hx.comp_sub_right y).const_mul ‖inverseKernel f.test y‖).mul_const ‖B‖)
        ((cq.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      exact Eventually.of_forall fun x => (norm y x).le
    · simp only [Function.uncurry_apply_pair,each]
      exact ((inverseKernel f.test).integrable.norm.mul_const _).mul_const _
  have ig : Integrable (fun x => inverseKernel g.test x • U.act (d x) B) :=
    smear_integrable volume (inverseKernel g.test) ca (fun _ => (U.norm _ B).le)
  have step (x) : inverseKernel h.test x • U.act (d x) B = ∫ y, Q y x := by
    unfold Q
    rw [integral_smul_const,kernel_product f g h eq]
  simp only [test_integral]
  change (∫ y, inverseKernel f.test y • U.act (d y) (∫ x, inverseKernel g.test x • U.act (d x) B)) =
    ∫ x, inverseKernel h.test x • U.act (d x) B
  simp_rw [step]
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [← (U.act (d y)).integral_comp_comm ig,← integral_smul,
    ← integral_add_right_eq_self (Q y) y]
  apply integral_congr_ae
  filter_upwards with x
  have a : d (x+y) = d y + d x := by simp only [d,smul_add,map_add,add_comm]
  simp only [Q,add_sub_cancel_right,a,map_smul,U.add,mul_smul]

#print axioms XuGap.EnergyUnits.test_integral
#print axioms XuGap.EnergyUnits.test_cost
#print axioms XuGap.EnergyUnits.test_product
end EnergyUnits
end XuGap
