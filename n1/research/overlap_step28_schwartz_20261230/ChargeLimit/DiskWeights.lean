import ChargeLimit.DualDensity
import ChargeLimit.DiskIntegral
import ChargeLimit.TaylorRead
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Compact

/-! A universal approximation of complex evaluation from real
interior samples. We approximate the Cauchy weights in sup norm.
This controls both variables of a kernel, even when the coefficients
of the finite formulas grow without bound. -/
noncomputable section
open Filter Metric Complex
open scoped Topology ComplexConjugate
namespace ChargeLimit.Reflection
open Ordered

abbrev Rim (R : ℝ) := ↥(sphere (0:ℂ) R)
abbrev Weight (R : ℝ) := C(Rim R,ℂ)

def coordinate (R : ℝ) : Weight R := ⟨Subtype.val,continuous_subtype_val⟩
def line (R : ℝ) (z : ℂ) : Weight R := coordinate R - z • (1 : Weight R)
def weight (R : ℝ) (z : ℂ) : Weight R := Ring.inverse (line R z)

variable {R : ℝ} {z : ℂ}

lemma line_apply (z : ℂ) (x : Rim R) : line R z x = x.val - z := by
  simp [line,coordinate]

lemma invertible (hz : z ∈ ball (0:ℂ) R) : IsUnit (line R z) := by
  apply (line R z).isUnit_iff_forall_ne_zero.mpr
  intro x
  rw [line_apply]
  exact sub_ne_zero.mpr fun he => (mem_sphere.mp x.property).not_lt (he.symm ▸ mem_ball.mp hz)

lemma weight_apply (hz : z ∈ ball (0:ℂ) R) (x : Rim R) :
    weight R z x = (x.val - z)⁻¹ := by
  have he := DFunLike.congr_fun (Ring.inverse_mul_cancel _ (invertible hz)) x
  rw [ContinuousMap.mul_apply,line_apply,ContinuousMap.one_apply] at he
  exact eq_inv_of_mul_eq_one_left he

lemma weight_diff (R : ℝ) : DifferentiableOn ℂ (weight R) (ball 0 R) := by
  have hd : Differentiable ℂ (line R) := by unfold line; fun_prop
  intro w hw
  exact ((differentiableAt_inverse (𝕜:=ℂ) (invertible hw)).comp w (hd w)).differentiableWithinAt

structure Formula where
  indices : Finset ℕ
  coeff : ℕ → ℂ

def Formula.sum (q : Formula) (R : ℝ) : Weight R :=
  ∑ i ∈ q.indices, q.coeff i • weight R (node i)

lemma weight_closure (hz : z ∈ ball (0:ℂ) R) : weight R z ∈
    closure (Set.range (fun q : Formula => q.sum R)) := by
  let v := fun i => weight R (node i)
  let S := Submodule.span ℂ (Set.range v)
  have hS : (S : Set (Weight R)) ⊆ Set.range (fun q : Formula => q.sum R) := by
    intro x hx
    have hr : x ∈ LinearMap.range (Finsupp.linearCombination ℂ v) := by
      rw [Finsupp.range_linearCombination]
      exact hx
    obtain ⟨q,rfl⟩ := hr
    exact ⟨⟨q.support,q⟩,(Finsupp.linearCombination_apply ℂ q).symm⟩
  apply closure_mono hS
  apply Reconstruction.closure_of_duals S
  intro F hF
  have ha : AnalyticOnNhd ℂ (F ∘ weight R) (ball 0 R) :=
    (F.differentiable.comp_differentiableOn (weight_diff R)).analyticOnNhd isOpen_ball
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hz)
  have ht : Tendsto (fun i => (node i:ℂ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun i =>
      ofReal_ne_zero.mpr (node_pos _).ne'⟩
  have hf : ∃ᶠ w in 𝓝[≠] (0:ℂ), (F ∘ weight R) w = (fun _ => (0:ℂ)) w :=
    ht.frequently (Frequently.of_forall fun i => hF _ (Submodule.subset_span (Set.mem_range_self i)))
  exact ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_ball (0:ℂ) R).isPreconnected (mem_ball_self hR) hf hz

theorem formulas (hz : z ∈ ball (0:ℂ) R) :
    ∃ q : ℕ → Formula, Tendsto (fun j => (q j).sum R) atTop (𝓝 (weight R z)) := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp (weight_closure hz)
  choose q hq using hp
  exact ⟨q,ht.congr fun j => (hq j).symm⟩

end ChargeLimit.Reflection
