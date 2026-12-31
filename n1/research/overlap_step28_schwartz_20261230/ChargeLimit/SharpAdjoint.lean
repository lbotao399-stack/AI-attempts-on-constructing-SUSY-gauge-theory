import ChargeLimit.SharpLift

/-! Reflection on scalar entries gives precisely the required
adjoint of the compact spatial rows. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open Ordered Tubes
variable {K : Flow E} {size : D → ℝ} {step : ℝ → Three → D → D}

namespace Model
variable (W : Model K size step) (B : Insertions size step)

def rows : Rows K := fun l => W.smeared (B l)

lemma rows_entry (l : Paper.Field) {e : ℝ} (he : Scale e) {f : Profile}
    (hf : HasCompactSupport (⇑f)) (x y : D) :
    ⟪W.eval x,(W.rows B l).read e f (W.eval y)⟫_ℂ = (B l).value e f x y :=
  W.read_entry _ he hf x y

lemma adjoint_entry (l : Paper.Field) {e : ℝ} (he : Scale e) {f : Profile}
    (hf : HasCompactSupport (⇑f)) (x y : D) :
    ⟪W.eval x,star ((W.rows B l).read e f) (W.eval y)⟫_ℂ =
      star ((B l).value e f y x) := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← W.rows_entry B l he hf,star_inner_eq]

lemma sum_entry (l : Paper.Field) {e : ℝ} (he : Scale e) {f : Profile}
    (hf : HasCompactSupport (⇑f)) (x y : D) :
    ⟪W.eval x,(∑ j, conjugation l j • (W.rows B j).read e
      (f.postcompCLM Complex.conjCLE.toContinuousLinearMap)) (W.eval y)⟫_ℂ =
      ∑ j, conjugation l j * (B j).value e
        (f.postcompCLM Complex.conjCLE.toContinuousLinearMap) x y := by
  have hh : HasCompactSupport (⇑(f.postcompCLM Complex.conjCLE.toContinuousLinearMap)) :=
    hf.comp_left (g:=star) (star_zero _)
  rw [sum_apply,inner_sum]
  simp only [smul_apply,inner_smul_right,W.rows_entry B _ he hh]

theorem reflected_iff : Reflected (W.rows B) ↔ Reversal B := by
  constructor
  · intro h l e he f hf x y
    rw [← W.adjoint_entry B l he hf,h.row l e he f hf,W.sum_entry B l he hf]
  intro h
  refine ⟨W.reflect,fun l e he f hf => W.toWords.determine fun x y => ?_⟩
  rw [W.adjoint_entry B l he hf,h l e he f hf,W.sum_entry B l he hf]

end Model
end ChargeLimit.Heat
