import ChargeLimit.ChartHessian
import ChargeLimit.ChartFree

/-! The coordinate gradient on the product chart, with the tree and crossing components removed. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {X Y : Field N}

def unit (i : Index N) : Field N := fun j => if i = j then 1 else 0

lemma expand (X : Field N) : ∑ i, X i • unit i = X := by
  ext j
  simp [Finset.sum_apply,unit,mul_ite]

lemma unit_norm (i : Index N) : ‖unit i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  unfold unit
  split <;> simp

lemma outside (p : Face N) {i : Index N} (h : ¬visits p i.1) : here p (unit i) = 0 := by
  refine Prod.ext rfl ?_
  funext j a
  have hn : i ≠ (slot p j,a) := by rintro rfl; exact h (hit p j)
  exact if_neg hn

def coords (f : Field N →L[ℝ] ℝ) : Field N := fun i => f (unit i)

lemma eval (f : Field N →L[ℝ] ℝ) (X : Field N) : inner (coords f) X = f X := by
  conv_rhs => rw [← expand X,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

lemma eval_free (f : Field N →L[ℝ] ℝ) (h : Free X) : inner (mask N (coords f)) X = f X := by
  rw [inner_mask,h.eq,eval]

def grad (c : SU2 → ℝ) (s : ℝ) (X : Field N) :=
  mask N (coords (fderiv ℝ (action c s) X))

lemma grad_free (c : SU2 → ℝ) (s : ℝ) (X : Field N) : Free (grad c s X) := masked _

lemma grad_apply (X : Field N) (hy : Free Y) :
    inner (grad c s X) Y = fderiv ℝ (action c s) X Y := eval_free _ hy

lemma inner_sub (X Y Z : Field N) : inner (X-Y) Z = inner X Z - inner Y Z := by
  simp only [inner,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma inner_self (X : Field N) : inner X X = sq X := by simp only [inner,sq,pow_two]

lemma grad_eq_zero : grad c s X = 0 ↔
    ∀ Y : Field N, Free Y → fderiv ℝ (action c s) X Y = 0 := by
  constructor
  · intro h Y hy
    rw [← grad_apply X hy,h]
    simp [inner]
  intro h
  funext i
  rw [grad,mask_apply]
  split
  · rfl
  next hi =>
    apply h
    intro j hj
    exact if_neg (fun he : i = j => hi (he.symm ▸ hj))

end ChargeLimit.Chart
