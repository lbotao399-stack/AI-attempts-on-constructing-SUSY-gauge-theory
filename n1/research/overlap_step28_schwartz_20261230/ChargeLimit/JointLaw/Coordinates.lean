import ChargeLimit.JointLaw.Conditional
import ChargeLimit.PlaquetteCoordinates

/-! The three real color coordinates and the real diagonal give the exact operator chord in four Euclidean coordinates. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}

def scalar (g : SU2) := (g.val 0 0).re

def loss (v : Fin 3 → ℝ) (g : SU2) := ∑ i, (component g i - v i)^2

lemma loss_nn (v : Fin 3 → ℝ) (g : SU2) : 0 ≤ loss v g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma loss_cont (v : Fin 3 → ℝ) : Continuous (loss v) :=
  continuous_finsetSum _ fun i _ => ((Plaquette.component_cont i).sub continuous_const).pow _

lemma scalar_eq (g : SU2) : chord g ^ 2 = 2 * (1 - scalar g) := by
  rw [← Force.energy_eq,energy,Force.tr,Matrix.trace_fin_two,(quaternion_su g).1]
  simp only [scalar,Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

lemma dot (g h : SU2) :
    scalar (g⁻¹ * h) = scalar g * scalar h + ∑ i, component g i * component h i := by
  change ((star g.val * h.val) 0 0).re = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,(quaternion_su h).2]
  simp only [Matrix.star_apply,(quaternion_su g).2,Complex.star_def,Complex.add_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]
  simp [scalar,component,Fin.sum_univ_three]
  ring

lemma unit (g : SU2) : scalar g ^ 2 + ∑ i, component g i ^ 2 = 1 := by
  rw [Plaquette.component_sq,Contact.energy,scalar]
  ring

lemma distance_eq (g h : SU2) :
    deviation h g = (scalar g - scalar h)^2 + loss (component h) g := by
  have he := Laplace.move g (g⁻¹*h)
  rw [show g.val * (g⁻¹*h).val = h.val from congrArg Subtype.val (mul_inv_cancel_left g h),
    norm_sub_rev] at he
  rw [deviation,he,scalar_eq,dot,loss]
  have ht (i : Fin 3) : (component g i - component h i)^2 =
      component g i ^ 2 + component h i ^ 2 - 2*(component g i * component h i) := by ring
  simp only [ht,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [unit g,unit h]

end ChargeLimit.JointLaw
