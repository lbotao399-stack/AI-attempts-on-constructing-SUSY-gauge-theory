import ActualAuthorPanePhysicalReads432
import Paper.Transport
import Paper.Wilson

/-! Exact equality of the author's normalized Frobenius chord and Paper's
operator chord on the same SU(2) group. The nonzero difference is a positive
scalar times a unit quaternion, not a general U(2) matrix. -/
noncomputable section
set_option autoImplicit false
namespace Paper
open YM YM.CF YM.CF.SU YM.CF.Skye YM.CF.Cube YM.Lattice
open Matrix

lemma actualAuthorDifferenceQuaternion432 (g : SU2) :
    Quaternion' (g.val - 1) := by
  have hg := quaternion_su g
  constructor
  · simpa only [Matrix.sub_apply,Matrix.one_apply_eq,star_sub,star_one] using
      congrArg (fun z : ℂ => z-1) hg.1
  · simpa [Matrix.sub_apply,Matrix.one_apply,star_sub] using hg.2

section Frob
open scoped Matrix.Norms.Frobenius

lemma actualAuthorFrobChordPolar432 (u : E) (r : ℝ) (hr : 0 < r) (g : SU2)
    (h : (ofE u).val-1 = (r:ℂ) • g.val) :
    SU.group.chord u = r := by
  unfold Gauge.chord
  change ‖(ofE u).val-1‖ / Real.sqrt 2 = r
  rw [h,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
    Gauge.unitary_frob _ (mem_unitaryGroup_iff.mp
      (mem_specialUnitaryGroup_iff.mp g.property).1)]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'

end Frob

section OpNorm
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra

lemma actualAuthorOpChordPolar432 (u : E) (r : ℝ) (hr : 0 < r) (g : SU2)
    (h : (ofE u).val-1 = (r:ℂ) • g.val) :
    size (ofE u) = r := by
  have hn : ‖g.val‖ = 1 := by
    simpa using CStarRing.norm_mul_mem_unitary (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (unitary_su g)
  unfold size
  rw [h,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,hn,mul_one]

theorem actualAuthorPhysicalChord432 (u : E) :
    SU.group.chord u = size (ofE u) := by
  by_cases h : (ofE u).val - 1 = 0
  · have hu : u = 1 := SU.group.mat_injective (sub_eq_zero.mp h)
    subst u
    simp [size]
  · obtain ⟨r,hr,g,hRg⟩ :=
      quaternion_polar ((ofE u).val-1) (actualAuthorDifferenceQuaternion432 (ofE u)) h
    exact (actualAuthorFrobChordPolar432 u r hr g hRg).trans
      (actualAuthorOpChordPolar432 u r hr g hRg).symm

theorem actualAuthorPhysicalFaceFlag432 {n : Side} (V : Pane n)
    (t : ℝ) (x : Seat n) :
    x ∈ RG.flags t V ↔ ∃ p : Face (Per (More n)),
      x ∈ RG.touched p ∧
      t < size (plaquette (actualPanePhysicalEquiv432 n V) p.1 p.2.val.1 p.2.val.2) := by
  rw [RG.flags_spec]
  simp_rw [actualAuthorPhysicalChord432,actualPanePhysicalFaceRead432]

end OpNorm
end Paper
