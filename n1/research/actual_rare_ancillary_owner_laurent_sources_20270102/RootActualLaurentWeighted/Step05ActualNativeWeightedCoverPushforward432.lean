import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Absolute weighted grouping of a genuine numbered coefficient
cover onto an arbitrary (possibly infinite) output roster. Every
signed occurrence is retained; no finite-volume factor or selected
representative. This is the actual pre-sum Laurent lift receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeWeightedCoverPushforward432 {A B:Type}[DecidableEq B]
    (φ:A→B)(g:A→ℝ)(w:B→ℝ)(hw:∀b,1≤w b)
    (hF:Summable (fun a=>w (φ a)*|g a|)):
    let F:=fun b:B=>w b*|∑'a:A,if φ a=b then g a else 0|
    Summable F∧∑'b,F b≤∑'a,w (φ a)*|g a|:=by
  classical
  intro F
  let H:=fun a:A=>w (φ a)*|g a|
  let M:=fun b:B=>∑'a:φ ⁻¹' {b},H a
  have hHa:∀a,0≤H a:=fun a=>mul_nonneg (by linarith [hw (φ a)]) (abs_nonneg _)
  have hG:Summable (fun a=>|g a|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _)
    (fun a=>by simpa only [one_mul,H] using mul_le_mul_of_nonneg_right (hw (φ a)) (abs_nonneg (g a))) hF
  have hM:HasSum M (∑'a,H a):=hF.hasSum.tsum_fiberwise φ
  have hpoint(b:B):F b≤M b:=by
    have he:(∑'a:A,if φ a=b then g a else 0)=∑'a:φ ⁻¹' {b},g a:=by
      rw [tsum_subtype]
      apply tsum_congr
      intro a
      by_cases h:φ a=b <;>simp [Set.indicator,h]
    unfold F M
    rw [he]
    calc
      _≤w b*(∑'a:φ ⁻¹' {b},|g a|):=mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (show Summable (fun a:φ ⁻¹' {b}=>‖g a‖) from by rw [show (fun a:φ ⁻¹' {b}=>‖g a‖) = (fun a:φ ⁻¹' {b} => |g a|) from by funext; rw [Real.norm_eq_abs]]; exact hG.subtype (φ ⁻¹' {b})))
        (by linarith [hw b])
      _=∑'a:φ ⁻¹' {b},H a:=by
        rw [←tsum_mul_left]
        apply tsum_congr
        intro a
        have ha:φ a.val=b:=a.property
        simp only [H,ha]
  have hS:Summable F:=Summable.of_nonneg_of_le
    (fun b=>mul_nonneg (by linarith [hw b]) (abs_nonneg _)) hpoint hM.summable
  exact ⟨hS,(hS.tsum_le_tsum hpoint hM.summable).trans_eq hM.tsum_eq⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedCoverPushforward432
