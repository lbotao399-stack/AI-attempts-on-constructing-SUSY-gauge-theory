import ChargeLimit.SlideGauge
import ChargeLimit.SlideTwirl

/-! The first variation at four conjugate backgrounds is one real linear functional evaluated on four cancelling physical velocities. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable {g : Fields N → ℝ}

lemma rotate_product (r : SU2) (P : ℝ → GaugeField N) (A : Tree.Links N)
    (t : ℝ) (F : Space N) :
    rotate r⁻¹ (field P A t (twist r F)) = rotate r⁻¹ (path P A t) * fill 1 F := by
  rw [translate,base_twist]
  funext e
  simp only [rotate,gaugeTransform,Pi.mul_apply,inv_inv]
  group

lemma vary_twist (hg : Invariant g) (r : SU2) (P : ℝ → GaugeField N) (A : Tree.Links N)
    (t : ℝ) (F : Space N) :
    deform P A g t (twist r F) = g (turned r (matrices P A t) * base F) := by
  rw [deform_eq,← hg r⁻¹,rotate_product]
  congr 1
  funext e
  simp only [rotate,gaugeTransform,point,Pi.mul_apply,inv_inv]
  rfl

lemma turned_zero (k : Tangent P A) (r : SU2) : turned r (matrices P A 0) = 1 := by
  rw [matrices,(velocity k).cold]
  funext e
  have h : (r⁻¹).val * r.val = 1 := congrArg Subtype.val (inv_mul_cancel r)
  change (r⁻¹).val * 1 * r.val = 1
  rwa [mul_one]

lemma turned_deriv (k : Tangent P A) (r : SU2) :
    HasDerivAt (fun t => turned r (matrices P A t)) (turned r (velocityMatrix (optimum N A))) 0 := by
  refine hasDerivAt_pi.mpr (fun e => ?_)
  exact ((tangent_edge k e).matrix.const_mul (r⁻¹).val).mul_const r.val

lemma variation (k : Tangent P A) (hg : Invariant g) (hd : ContDiff ℝ 2 g) (r : SU2)
    (F : Space N) : Taylor.first (deform P A g) (twist r F) =
      fderiv ℝ g (base F) (turned r (velocityMatrix (optimum N A)) * base F) := by
  have h := (turned_deriv k r).mul_const (base F)
  have he := ((hd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ h).deriv
  simp only [turned_zero k,one_mul,Function.comp_def] at he
  simp only [Taylor.first,vary_twist hg]
  exact he

theorem four (k : Tangent P A) (hg : Invariant g) (hd : ContDiff ℝ 2 g) (F : Space N) :
    let v := Taylor.first (deform P A g)
    v (twist 1 F) + v (twist (quarter 0) F) + v (twist (quarter 1) F) +
      v (twist (quarter 2) F) = 0 := by
  simp only [variation k hg hd,← map_add,← add_mul,cancel,zero_mul,map_zero]

end Model

end ChargeLimit.Thermal
