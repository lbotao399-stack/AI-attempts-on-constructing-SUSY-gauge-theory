import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Ordered same-source P3 normalization. The column domain is the
finite signed charged coordinate bank, with one complete common
physical array space as output. This does not supply its actual
selected local operator bounds. -/

noncomputable section
open scoped BigOperators
namespace U07NormalizedColumn
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem normalized_sub (P : E →L[ℂ] V) (Bc Bp : V →L[ℂ] E)
    (Rc Rp : V →L[ℂ] V)
    (hc : (P.comp Bc).comp Rc = ContinuousLinearMap.id ℂ V)
    (hp : Rp.comp (P.comp Bp) = ContinuousLinearMap.id ℂ V) :
    Bc.comp Rc - Bp.comp Rp =
      ((ContinuousLinearMap.id ℂ E - (Bp.comp Rp).comp P).comp (Bc-Bp)).comp Rc := by
  ext x
  have h1 : P (Bc (Rc x)) = x := congrArg (fun f : V →L[ℂ] V => f x) hc
  have h2 : Rp (P (Bp (Rc x))) = Rc x :=
    congrArg (fun f : V →L[ℂ] V => f (Rc x)) hp
  simp only [ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,map_sub,h1,h2]
  abel

theorem normalized_sub_bound (P : E →L[ℂ] V) (Bc Bp : V →L[ℂ] E)
    (Rc Rp : V →L[ℂ] V)
    (hc : (P.comp Bc).comp Rc = ContinuousLinearMap.id ℂ V)
    (hp : Rp.comp (P.comp Bp) = ContinuousLinearMap.id ℂ V) :
    ‖Bc.comp Rc-Bp.comp Rp‖ ≤
      ((1+‖Bp.comp Rp‖*‖P‖)*‖Bc-Bp‖)*‖Rc‖ := by
  rw [normalized_sub P Bc Bp Rc Rp hc hp]
  have hleft : ‖ContinuousLinearMap.id ℂ E-(Bp.comp Rp).comp P‖ ≤
      1+‖Bp.comp Rp‖*‖P‖ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      (ContinuousLinearMap.opNorm_comp_le _ _))
  calc
    _ ≤ ‖(ContinuousLinearMap.id ℂ E-(Bp.comp Rp).comp P).comp (Bc-Bp)‖*‖Rc‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖ContinuousLinearMap.id ℂ E-(Bp.comp Rp).comp P‖*‖Bc-Bp‖)*‖Rc‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hleft (norm_nonneg _)) (norm_nonneg _)

/-- Sum the true backward zero-reading contraction without multiplying
a per-step polynomial loss along its homogeneous part. -/
theorem backward_sum (N : ℕ) (d eps : ℕ → ℝ) (q C : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hd0 : 0 ≤ d 0)
    (hN : d N = 0)
    (hstep : ∀ j < N, d j ≤ q*d (j+1)+C*eps j) :
    (∑ j ∈ Finset.range N, d j) ≤
       C * (∑ j ∈ Finset.range N, eps j) / (1-q) := by
  have hs := Finset.sum_le_sum (s := Finset.range N)
    (fun j hj => hstep j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  have hshift : (∑ j ∈ Finset.range N, d (j+1)) + d 0 =
      (∑ j ∈ Finset.range N, d j) + d N := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
  rw [hN,add_zero] at hshift
  have hh : (∑ j ∈ Finset.range N, d (j+1)) ≤
      ∑ j ∈ Finset.range N, d j := by linarith
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  have h := mul_le_mul_of_nonneg_left hh hq
  nlinarith only [hs,h]

#print axioms U07NormalizedColumn.normalized_sub
#print axioms U07NormalizedColumn.normalized_sub_bound
#print axioms U07NormalizedColumn.backward_sum
end U07NormalizedColumn
