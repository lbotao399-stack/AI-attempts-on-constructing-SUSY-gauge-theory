import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Quantitative transfer from a reference quotient floor to the
actual gauge completion. Gauge null directions are eliminated
using the same LR=G and left inverse price of G. The reference
floor is a distance-to-gauge estimate, not an assumed lower
bound on the completed physical matrix. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {E F Z:Type}
  [NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup F][NormedSpace ℝ F]
  [NormedAddCommGroup Z][NormedSpace ℝ Z]

theorem rawTopNativeGaugeCompletionUniformReceiver432
    (D:E→ₗ[ℝ]F)(R:Z→ₗ[ℝ]E)(L:E→ₗ[ℝ]Z)(G:Z→ₗ[ℝ]Z)
    (K CR CL CG:ℝ)(hK:0≤K)(hCR:0≤CR)(hCL:0≤CL)(hCG:0≤CG)
    (hR:∀q,‖R q‖≤CR*‖q‖)(hL:∀v,‖L v‖≤CL*‖v‖)
    (hG:∀q,‖q‖≤CG*‖G q‖)(hLR:∀q,L (R q)=G q)
    (hRef:∀v:E,∃q:Z,‖v-R q‖≤K*‖D v‖):
    ∀v:E,‖v‖≤K*(1+CR*CG*CL)*‖D v‖+(CR*CG)*‖L v‖:=by
  intro v
  obtain ⟨q,hq⟩:=hRef v
  let v0:=v-R q
  have hv:v=v0+R q:=by unfold v0; abel
  have hq0:‖v0‖≤K*‖D v‖:=hq
  have he:G q=L v-L v0:=by
    rw [←hLR]
    unfold v0
    rw [map_sub]
    abel
  have hqnorm:‖q‖≤CG*(‖L v‖+CL*‖v0‖):=by
    refine (hG q).trans ?_
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hCG
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) (hL v0))
  have hRnorm:‖R q‖≤CR*(CG*(‖L v‖+CL*‖v0‖)):=(hR q).trans (mul_le_mul_of_nonneg_left hqnorm hCR)
  calc
    ‖v‖=‖v0+R q‖:=congrArg norm hv
    _≤‖v0‖+‖R q‖:=norm_add_le _ _
    _≤‖v0‖+CR*(CG*(‖L v‖+CL*‖v0‖)):=add_le_add (le_refl _) hRnorm
    _=(1+CR*CG*CL)*‖v0‖+CR*CG*‖L v‖:=by ring
    _ ≤ _ := by
      have hn:0≤1+CR*CG*CL:=by positivity
      have hh:=mul_le_mul_of_nonneg_left hq0 hn
      linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeCompletionUniformReceiver432
