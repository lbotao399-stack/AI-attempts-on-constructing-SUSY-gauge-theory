import ChargeLimit.StationRange

/-! Envelope and second derivatives in the physical coarse coordinates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma pullback (f : F → ℝ) (P : E →L[ℝ] F) (x : E) (h : ContDiffAt ℝ 2 f (P x)) (y z : E) :
    hessian (f ∘ P) x y z = hessian f (P x) (P y) (P z) := by
  let T : (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := P.precomp ℝ
  have he : fderiv ℝ (f ∘ P) =ᶠ[𝓝 x] T ∘ (fderiv ℝ f ∘ P) := by
    filter_upwards [(P.continuous.tendsto x).eventually (h.eventually (by norm_num))] with u hu
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp u P.hasFDerivAt).fderiv
  have hd := T.hasFDerivAt.comp x
    (((one h).differentiableAt one_ne_zero).hasFDerivAt.comp x P.hasFDerivAt)
  rw [hessian,he.fderiv_eq,hd.fderiv]
  rfl

def reduced (s : ℝ) (A : Tree.Links N) := action c s (L.lift s A)

lemma reduced_eq : L.reduced s (N:=N) = L.value s ∘ (seed N).toContinuousLinearMap := rfl

variable {A : Tree.Links N}

lemma differentiable (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) :
    ContDiffAt ℝ ∞ (L.reduced s) A :=
  (L.smooth_value hs ((seed_le _).trans_lt ha)).comp A (seed N).toContinuousLinearMap.contDiff.contDiffAt

lemma analytic_reduced (ha : ‖A‖ < L.margin) : ContDiffAt ℝ ω (L.reduced 0) A :=
  (L.analytic_value ((seed_le _).trans_lt ha)).comp A (seed N).toContinuousLinearMap.contDiff.contDiffAt

lemma coarse (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) (B D : Tree.Links N) :
    hessian (L.reduced s) A B D =
      hessian (L.value s) (seed N A) (seed N B) (seed N D) :=
  pullback _ (seed N).toContinuousLinearMap A
    ((L.smooth_value hs ((seed_le _).trans_lt ha)).of_le
      (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))) _ _

theorem reduced_schur (hs : |s| ≤ L.radius) (ha : ‖A‖ < L.margin) (B D : Tree.Links N) :
    hessian (L.reduced s) A B D = hessian (action c s) (L.lift s A)
      (fderiv ℝ (L.lift s) A B) (fderiv ℝ (L.lift s) A D) := by
  rw [L.coarse hs ha,L.schur hs ((seed_le _).trans_lt ha),(L.lift_derivative hs ha).fderiv]
  rfl

end Bounds

end ChargeLimit.Chart
