import ChargeLimit.TiltGaussian
import ChargeLimit.TiltOrder

/-! Per-coordinate second moments and exponential comparison at a fixed excursion threshold. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}
variable {L : Space I →L[ℝ] ℝ} {t a b : ℝ}

def Centered (r : ℝ) (V : Space I → ℝ) := ∀ i : I, mean r V (fun x => x i) = 0

def coordinate (i : I) : Space I →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma coordinate_unit (i : I) : varianceScale (coordinate i) = 1 := by
  simp [varianceScale,coordinate,axis,Pi.single_apply]

lemma Lower.square (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r) (hk : 0 < κ)
    (hd : Potential r V) (hc : Centered r V) (i : I) :
    mean r V (fun x => x i ^ 2) ≤ 1/κ := by
  have he := hs.variance hr hk hd (coordinate i)
  rw [coordinate_unit,covariance,show mean r V (coordinate i) = 0 from hc i,mul_zero,sub_zero] at he
  simp only [sq]
  exact he

def pair (κ a y : ℝ) := Real.exp (κ*a*y-κ*a^2) + Real.exp (-(κ*a)*y-κ*a^2)

lemma Lower.pair_bound (hs : Lower r κ (fun _ => 1) V) (hr : 0 < r) (hk : 0 < κ)
    (hd : Potential r V) (hc : Centered r V) (a : ℝ) (i : I) :
    mean r V (fun x => pair κ a (x i)) ≤ 2 * Real.exp (-κ*a^2/2) := by
  have hl (t : ℝ) (ht : t^2 = (κ*a)^2) :
      mean r V (fun x => Real.exp (t*x i-κ*a^2)) ≤ Real.exp (-κ*a^2/2) := by
    have he := hs.laplace hr hk hd (coordinate i) t (κ*a^2)
    rw [coordinate_unit,show mean r V (coordinate i) = 0 from hc i,ht] at he
    refine he.trans_eq (congrArg Real.exp ?_)
    field_simp
    ring
  have hf (t : ℝ) : Regular r (fun x : Space I => Real.exp (t*x i-κ*a^2)) :=
    fun x _ => ((continuousAt_const.mul (continuousAt_apply i x)).sub continuousAt_const).rexp
  unfold pair
  rw [mean_add hr hd (hf _) (hf _),two_mul]
  exact add_le_add (hl _ rfl) (hl _ (neg_sq _))

end ChargeLimit.Brascamp.Mesh
