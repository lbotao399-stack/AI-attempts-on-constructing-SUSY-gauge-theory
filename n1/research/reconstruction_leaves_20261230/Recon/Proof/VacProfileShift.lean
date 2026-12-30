import Recon.Stmt.Vacuum
/-! The node `ProfileShift`. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory Filter Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi

namespace Recon.Vac

/-- **`ProfileShift`.** -/
theorem profileShift : ProfileShift := by
  rintro τ r d y f y0 d0 dr hy ⟨cs, η, χ, e, sη, iη, one⟩
  refine ⟨?_, η, fun z => χ (z - fun k => y k.succ), fun x => ?_, sη, iη, fun z hz => one _ ?_⟩
  · have : (Deriv.tr y f : E4 → ℂ) = f ∘ (Homeomorph.addRight (-y)) := by ext x; simp [sub_eq_add_neg]
    rw [this]; exact cs.comp_homeomorph _
  · simp only [Deriv.tr, SchwartzMap.compSubConstCLM_apply]
    rw [e]; simp only [PiLp.sub_apply, y0, sub_zero]; rfl
  · have hy' : ∑ k : Fin 3, y k.succ ^ 2 ≤ d ^ 2 := by simpa [spaceSq] using hy
    let a : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 _).symm z
    let b : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 _).symm fun k => y k.succ
    have na : ‖a‖ ≤ r - d := by
      rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩; simpa [a] using hz
    have nb : ‖b‖ ≤ d := by
      rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_iff.2 ⟨d0, ?_⟩; simpa [b] using hy'
    have h : ‖a - b‖ ≤ r := (norm_sub_le a b).trans (by linarith)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h2
    simpa [a, b] using h2

end Recon.Vac
