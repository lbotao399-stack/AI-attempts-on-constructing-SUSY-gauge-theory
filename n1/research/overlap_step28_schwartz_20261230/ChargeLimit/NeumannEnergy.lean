import ChargeLimit.NeumannLower
import ChargeLimit.NeumannRiemann

/-! A continuous majorant extends squared forward differences across the reflecting boundary. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def cost (m : I → ℝ) (f : Space I → ℝ) (x : Space I) :=
  ∑ i, m i * (partialAt f i x)^2

def budget (V : Space I → ℝ) (m : I → ℝ) (f : Space I → ℝ) (h : ℝ) (x : Space I) :=
  ∑ i, m i * (density V (move x h i) * (delta f i h x)^2)

def Smooth (r : ℝ) (f : Space I → ℝ) := ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 f x
def Potential (r : ℝ) (V : Space I → ℝ) := ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 V x

omit [Fintype I] in
lemma density_cont (h : ContinuousAt V x) : ContinuousAt (density V) x := h.neg.rexp

lemma Smooth.cost_cont (hf : Smooth r f) (m : I → ℝ) (hx : x ∈ closedBall 0 r) :
    ContinuousAt (cost m f) x :=
  tendsto_finsetSum _ fun i _ => ((partial_cont i (hf x hx)).tendsto.pow 2).const_mul (m i)

lemma budget_jet (hv : Potential r V) (hf : Smooth r f) (m : I → ℝ) :
    Jet r (budget V m f) (fun x => density V x * cost m f x) := by
  refine ⟨fun x hx => (density_cont (hv x hx).continuousAt).mul (hf.cost_cont m hx),?_⟩
  intro x hx
  have hd := density_cont (hv x hx).continuousAt
  simp only [cost,Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [mul_left_comm (density V x)]
  exact (((hd.tendsto.comp (move_to i x)).mul ((forward i (hf x hx)).pow 2)).const_mul (m i))

lemma major (hr : 0 < r) (hm : ∀ i, 0 < m i) (V f : Space I → ℝ) (n : ℕ+) :
    (box I n).energy (weight V r) m (f ∘ point r) ≤
      width r n ^ 2 * ∑ k : Key I n, budget V m f (width r n) (point r k) := by
  unfold budget
  rw [Finset.sum_comm]
  simp only [Grid.energy,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  by_cases he : (box I n).live i k
  · rw [Grid.D,if_pos he]
    change m i * (weight V r (step i k) * (f (point r (step i k)) - f (point r k))^2) ≤ _
    rw [weight,step_move r he,delta,div_pow]
    have hw := width_pos hr n
    exact le_of_eq (by field_simp)
  rw [Grid.D,if_neg he]
  have hp := hm i
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero,mul_zero,density]
  positivity

end ChargeLimit.Brascamp.Mesh
