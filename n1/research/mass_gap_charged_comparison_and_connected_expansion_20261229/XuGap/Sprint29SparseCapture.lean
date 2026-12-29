import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# Local sparse capture without tight inverse columns

In the reference graph (p, X p), the inverse of the plus projection column
on the graph, extended by zero on its orthogonal complement, is [I, X†].
Thus the same weighted inverse used for the relative floor controls the
minus-sector reconstruction. A slow cutoff transfers this local mass to
the fixed sparse roots even if a low mode also carries a diffuse component.
-/

noncomputable section

open scoped InnerProduct

namespace XuGap.Sprint29

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Weighted graph duality in the original complex metric. -/
theorem weighted_dual (X : E →L[ℂ] F) (W : E →L[ℂ] E) (hw : W† = W) :
    ‖X.comp W‖ = ‖W.comp (X†)‖ := by
  rw [← ContinuousLinearMap.adjoint.norm_map (X.comp W),
    ContinuousLinearMap.adjoint_comp, hw]

/-- For a pure minus mode (0,u), write its reference projection as (p,Xp).
The errors (-p,u-Xp) are the two components of the localized difference
of the two projections. No bound on the unweighted graph norm is used. -/
theorem localized_minus (X : E →L[ℂ] F) (W : E →L[ℂ] E) (J : F →L[ℂ] F)
    (hw : W† = W) (hj : ∀ v, ‖J v‖ ≤ ‖v‖)
    {D B : ℝ} (hd : ‖W.comp (X†)‖ ≤ D) {p a : E} {u b : F}
    (hp : -p = W a) (hu : u - X p = J b)
    (ha : ‖a‖ ≤ B * ‖J u‖) (hb : ‖b‖ ≤ B * ‖J u‖) :
    ‖u‖ ≤ (1 + D) * B * ‖J u‖ := by
  have hD := (norm_nonneg _).trans hd
  have hX : ‖X p‖ ≤ D * (B * ‖J u‖) := by
    calc
      ‖X p‖ = ‖(X.comp W) a‖ := by rw [ContinuousLinearMap.comp_apply, ← hp, map_neg, norm_neg]
      _ ≤ ‖X.comp W‖ * ‖a‖ := (X.comp W).le_opNorm a
      _ ≤ D * (B * ‖J u‖) := mul_le_mul ((weighted_dual X W hw).le.trans hd)
        ha (norm_nonneg _) hD
  have he := norm_le_norm_add_norm_sub (X p) u
  rw [norm_sub_rev, hu] at he
  have hy := (hj b).trans hb
  linarith only [he, hX, hy]

omit [CompleteSpace F] in
/-- On cutting off the mode, r is the sparse component and e the unobserved
one. The cap applies to e. The cutoff error in the complement is small. -/
theorem capture_cutoff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : F →L[ℂ] H) (hq : ∀ v, ‖Q v‖ ≤ ‖v‖)
    {u r e : F} {α β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hmass : α / 2 * ‖u‖ ≤ ‖r + e‖)
    (hcap : β * ‖e‖ ≤ ‖Q e‖)
    (hcomm : ‖Q (r + e)‖ ≤ β * α / 4 * ‖u‖) :
    β * α / 8 * ‖u‖ ≤ ‖r‖ := by
  have hl := mul_le_mul_of_nonneg_left (hmass.trans (norm_add_le r e)) hβ
  have hr := mul_le_mul_of_nonneg_right hβ1 (norm_nonneg r)
  have he := norm_sub_le (Q (r + e)) (Q r)
  rw [map_add, add_sub_cancel_left] at he
  rw [map_add] at hcomm
  linarith only [hl, hr, he, hcap, hcomm, hq r]

/-- Combine duality, weight tail, unobserved cap and commutator error.
The resulting constant is positive for positive α, β. -/
theorem sparse_capture {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (X : E →L[ℂ] F) (W : E →L[ℂ] E) (J : F →L[ℂ] F)
    (hw : W† = W) (hj : ∀ v, ‖J v‖ ≤ ‖v‖)
    {D B : ℝ} (hd : ‖W.comp (X†)‖ ≤ D) {p a : E} {u b : F}
    (hp : -p = W a) (hu : u - X p = J b)
    (ha : ‖a‖ ≤ B * ‖J u‖) (hb : ‖b‖ ≤ B * ‖J u‖)
    (Q : F →L[ℂ] H) (hq : ∀ v, ‖Q v‖ ≤ ‖v‖)
    {r e : F} {α β : ℝ} (hα : 0 < α) (hconstant : α * ((1 + D) * B) ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (htail : ‖J u‖ ≤ ‖r + e‖ + α / 2 * ‖u‖)
    (hcap : β * ‖e‖ ≤ ‖Q e‖)
    (hcomm : ‖Q (r + e)‖ ≤ β * α / 4 * ‖u‖) :
    β * α / 8 * ‖u‖ ≤ ‖r‖ := by
  have hl := localized_minus X W J hw hj hd hp hu ha hb
  have hm := mul_le_mul_of_nonneg_left hl hα.le
  have hn := mul_le_mul_of_nonneg_right hconstant (norm_nonneg (J u))
  apply capture_cutoff Q hq hβ.le hβ1 _ hcap hcomm
  linarith only [htail, hm, hn]

end XuGap.Sprint29

#print axioms XuGap.Sprint29.weighted_dual
#print axioms XuGap.Sprint29.localized_minus
#print axioms XuGap.Sprint29.capture_cutoff
#print axioms XuGap.Sprint29.sparse_capture
