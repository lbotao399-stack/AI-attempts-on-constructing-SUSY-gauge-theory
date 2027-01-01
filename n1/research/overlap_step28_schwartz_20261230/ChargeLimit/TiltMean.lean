import ChargeLimit.NeumannProduct

/-! Elementary calculus of cube expectations for functions regular at the closed cube. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def Regular (r : ℝ) (f : Space I → ℝ) := ∀ x ∈ closedBall 0 r, ContinuousAt f x

lemma Smooth.regular (hf : Smooth r f) : Regular r f := fun x hx => (hf x hx).continuousAt

lemma Potential.regular (hd : Potential r V) : Regular r V := fun x hx => (hd x hx).continuousAt

lemma Regular.add (hf : Regular r f) (hg : Regular r g) : Regular r (fun x => f x + g x) :=
  fun _ hx => (hf _ hx).add (hg _ hx)

lemma Regular.sub (hf : Regular r f) (hg : Regular r g) : Regular r (fun x => f x - g x) :=
  fun _ hx => (hf _ hx).sub (hg _ hx)

lemma Regular.mul (hf : Regular r f) (hg : Regular r g) : Regular r (fun x => f x * g x) :=
  fun _ hx => (hf _ hx).mul (hg _ hx)

lemma Regular.weighted (hf : Regular r f) (hd : Potential r V) (hr : 0 < r) :
    IntegrableOn (fun x => density V x * f x) (domain I r) :=
  (fixed fun _ hx => (hd.cont _ hx).mul (hf _ hx)).integrable hr

lemma mean_const (hr : 0 < r) (hd : Potential r V) (a : ℝ) :
    mean r V (fun _ => a) = a := by
  rw [mean,moment,integral_mul_const]
  exact mul_div_cancel_left₀ _ (hd.positive hr).ne'

lemma mean_add (hr : 0 < r) (hd : Potential r V) (hf : Regular r f) (hg : Regular r g) :
    mean r V (fun x => f x + g x) = mean r V f + mean r V g := by
  unfold mean moment
  simp only [mul_add,integral_add (hf.weighted hd hr) (hg.weighted hd hr),add_div]

lemma mean_sub (hr : 0 < r) (hd : Potential r V) (hf : Regular r f) (hg : Regular r g) :
    mean r V (fun x => f x - g x) = mean r V f - mean r V g := by
  unfold mean moment
  simp only [mul_sub,integral_sub (hf.weighted hd hr) (hg.weighted hd hr),sub_div]

lemma mean_sum {J : Type} [Fintype J] (hr : 0 < r) (hd : Potential r V) {u : J → Space I → ℝ}
    (hu : ∀ j, Regular r (u j)) : mean r V (fun x => ∑ j, u j x) = ∑ j, mean r V (u j) := by
  unfold mean moment
  simp only [Finset.mul_sum,integral_finsetSum _ (fun j _ => (hu j).weighted hd hr),
    Finset.sum_div]

end ChargeLimit.Brascamp.Mesh
