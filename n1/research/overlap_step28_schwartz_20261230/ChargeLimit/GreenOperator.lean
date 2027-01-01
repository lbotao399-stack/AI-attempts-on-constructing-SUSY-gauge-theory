import ChargeLimit.DampTheorem

/-! Free output rows of the true Hessian. No extension of the free input is needed to describe mixed rows. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {X Y Z : Field N}

def project (N : ℕ+) := (mask N).toContinuousLinearMap

def rows (N : ℕ+) : (Field N →L[ℝ] ℝ) →L[ℝ] Field N :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => mask N (coords f)
    map_add' := fun f g => by
      rw [← map_add]
      rfl
    map_smul' := fun t f => by
      rw [RingHom.id_apply,← map_smul]
      rfl }

def block (c : SU2 → ℝ) (s : ℝ) (X : Field N) :=
  rows N ∘L hessian (action c s) X

lemma block_apply (X Y : Field N) :
    block c s X Y = mask N (coords (hessian (action c s) X Y)) := rfl

lemma block_free (X Y : Field N) : Free (block c s X Y) := masked _

lemma block_eval (X Y : Field N) (h : Free Z) :
    inner (block c s X Y) Z = hessian (action c s) X Y Z := eval_free _ h

lemma Ready.derivative (h : Ready c s X) :
    HasFDerivAt (grad c s) (block c s X) X :=
  (rows N).hasFDerivAt.comp X ((one h.smooth).differentiableAt one_ne_zero).hasFDerivAt

lemma block_small (h : Ready c s X) {i : Index N} (e : ∀ j, Near 1 i j → Y j = Z j) :
    block c s X Y i = block c s X Z i := by
  rw [block_apply,block_apply,mask_apply,mask_apply,coords,coords,h.second,h.second]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hv : visits p i.1
  · rw [show here p Y = here p Z from depend hv e]
  rw [outside p hv,map_zero,map_zero]

end ChargeLimit.Chart
