import ChargeLimit.BornRegular
import ChargeLimit.BornDivergence

/-! Intrinsic real derivatives of matrix-valued separated kernels.
Here both current columns are in the two-orientation convention. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}
open scoped Matrix.Norms.L2Operator ContDiff
variable {μ : Fin 4}
abbrev Field := Fin 4 → Space → Mat

structure Diverges (F : Field) (G : Space → Mat) : Prop where
  smooth : ∀ μ x, x ≠ 0 → ContDiffAt ℝ 1 (F μ) x
  sum : ∀ x, x ≠ 0 → ∑ μ, fderiv ℝ (F μ) x (unit μ) = G x

lemma from_path {F : Space → Mat} {d : Mat} (hs : ContDiffAt ℝ 1 F x)
    (hu : HasDerivAt (fun t => F (walk x μ t)) d 0) :
    fderiv ℝ F x (unit μ) = d := by
  have hd : DifferentiableAt ℝ F (walk x μ 0) := by
    rw [walk_zero]
    exact hs.differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 (walk_deriv x μ)
  simpa only [walk_zero] using h.unique hu

lemma Diverges.scale {F : Field} {G : Space → Mat} (h : Diverges F G) (a : ℂ) :
    Diverges (fun μ x => a • F μ x) (fun x => a • G x) := by
  refine ⟨fun μ x hx => (contDiffAt_const (c:=a)).smul (h.smooth μ x hx),?_⟩
  intro x hx
  rw [← h.sum x hx,Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => by
    change fderiv ℝ (a • F μ) x (unit μ) = _
    rw [fderiv_const_smul (h.smooth μ x hx |>.differentiableAt (by simp))]
    rfl

theorem first_div (h : k ≠ l) :
    Diverges (first (gamma k * gamma l)) (fun _ => 0) := by
  refine ⟨fun μ _ hx => first_smooth hx _ μ,fun x hx => ?_⟩
  rw [← first_sum hx h]
  exact Finset.sum_congr rfl fun μ _ =>
    from_path (first_smooth hx _ μ) (first_walk hx μ _)

theorem second_div (M : Mat) : Diverges (second M) (fun x => (-4 * rad 4 x) • M) := by
  refine ⟨fun μ _ hx => second_smooth hx _ μ,fun x hx => ?_⟩
  rw [← second_sum hx M]
  exact Finset.sum_congr rfl fun μ _ =>
    from_path (second_smooth hx _ μ) (second_walk hx μ _)

end ChargeLimit.Born
