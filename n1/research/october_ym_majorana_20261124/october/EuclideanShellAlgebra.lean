-- SPDX-License-Identifier: Apache-2.0
import WardFormulationAudit
import YM.Work.A13

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Table Set MeasureTheory
open scoped Topology BigOperators

variable {G : Gauge} {C : Family G} {o : Extraction.Order}
    {S : Table C.book} (F : Spec.Final C o S)

/-- Infinitesimal rotation and translation on the actual correlation
quotient, in the orientation of the submission's one-parameter group. -/
theorem rotation_translation_bracket (d : ℕ) (a : Axis) (g : Ortho.Skew) (B : S.Field d) :
    F.sector.turns.lie (d+1) g (F.sector.derivatives.deriv d a B) -
      F.sector.derivatives.deriv d a (F.sector.turns.lie d g B) =
    ∑ k : Axis, ((g.val k a : ℝ) : ℂ) • F.sector.derivatives.deriv d k B := by
  let R := F.sector.turns
  let P := F.sector.derivatives
  have laws := F.phase.transport.spots
  have hcoord (k : Axis) : HasDerivAt
      (fun t : ℝ => (((Ortho.oneParameter g t).val k a : ℝ) : ℂ))
      ((g.val k a : ℝ) : ℂ) 0 := by
    simpa [Ortho.move, Work.A13.oneParameter_zero] using
      (Work.A13.hasDerivAt_coord g (basis a) k 0).ofReal_comp
  have hder (k : Axis) : HasDerivAt
      (fun t : ℝ => P.deriv d k (R.act d (Ortho.oneParameter g t) B))
      (P.deriv d k (R.lie d g B)) 0 := by
    let L := (P.deriv d k).toContinuousLinearMap.restrictScalars ℝ
    exact L.hasFDerivAt.comp_hasDerivAt 0 (laws.infinitesimal d g B)
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis))
    (fun k _ => (hcoord k).fun_smul (hder k))
  have he (t : ℝ) := laws.vector d (Ortho.oneParameter g t) a B
  have left := laws.infinitesimal (d+1) g (P.deriv d a B)
  have hfun : (fun t : ℝ => R.act (d+1) (Ortho.oneParameter g t) (P.deriv d a B)) =
      (fun t : ℝ => ∑ k : Axis, (((Ortho.oneParameter g t).val k a : ℝ) : ℂ) •
        P.deriv d k (R.act d (Ortho.oneParameter g t) B)) := funext he
  have h := left.unique (hfun.symm ▸ hd)
  simp [Work.A13.oneParameter_zero, R, P, laws.fixes, Matrix.one_apply, Finset.sum_add_distrib] at h
  rw [h]
  abel

/-- The angular stress shell on a differentiated quotient field reads the
rotated field derivative and the rotation of its coordinate axis together. -/
theorem angular_shell_on_translation (i : F.α.space.X) {n d : ℕ}
    {x : Points (n+1)} (hx : x ∈ conf _) (q : Fin n → S.Tag)
    {χ : E4 → ℝ} (hχ : Window x χ) (a : Axis) (g : Ortho.Skew) (B : S.Field d) :
    shellSpin (F.α.ensemble i) F.sector.energy χ g x q (F.sector.derivatives.deriv d a B) =
    S.useAt (F.α.ensemble i) x (Fin.cons ⟨d+1,
      F.sector.derivatives.deriv d a (F.sector.turns.lie d g B) +
        ∑ k : Axis, ((g.val k a : ℝ) : ℂ) • F.sector.derivatives.deriv d k B⟩ q) := by
  rw [(F.phase.phase.flux i).rotation hx q hχ g]
  have h := sub_eq_iff_eq_add.mp (rotation_translation_bracket F d a g B)
  apply congrArg (fun Y : S.Field (d+1) =>
    S.useAt (F.α.ensemble i) x (Fin.cons ⟨d+1, Y⟩ q))
  exact h.trans (add_comm _ _)

end YM.OctoberReview
#print axioms YM.OctoberReview.rotation_translation_bracket
#print axioms YM.OctoberReview.angular_shell_on_translation
