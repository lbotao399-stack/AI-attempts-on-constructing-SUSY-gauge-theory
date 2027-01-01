import ChargeLimit.BLGrid

/-! Exact summation by parts for the oriented birth and death rates. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}
variable [Fintype Ω]

lemma Rates.parts (h : G.Rates w a) (i : I) (f g : Ω → ℝ) :
    ∑ x, w x * f x * G.part a i g x =
      ∑ x, w (G.step i x) * G.D i f x * G.D i g x := by
  simp only [part,mul_sub,Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (G.step i) (fun x => w x * f x * G.D i g ((G.step i).symm x)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.symm_apply_apply]
  by_cases hx : G.live i x
  · rw [D,D,if_pos hx,if_pos hx,← h.balance hx]
    ring
  · simp [D,hx]

variable [Fintype I]

def pairing (w : Ω → ℝ) (f g : Ω → ℝ) := ∑ x, w x * f x * g x

def form (G : Grid I Ω) (w : Ω → ℝ) (f g : Ω → ℝ) :=
  ∑ i, ∑ x, w (G.step i x) * G.D i f x * G.D i g x

theorem Rates.apply (h : G.Rates w a) (f g : Ω → ℝ) :
    pairing w f (G.generator a g) = G.form w f g := by
  change (∑ x, w x * f x * ∑ i, G.part a i g x) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h.parts i f g

lemma Rates.symmetric (h : G.Rates w a) (f g : Ω → ℝ) :
    pairing w f (G.generator a g) = pairing w g (G.generator a f) := by
  rw [h.apply,h.apply]
  simp only [form,mul_right_comm]

lemma Rates.stationary (h : G.Rates w a) (f : Ω → ℝ) :
    ∑ x, w x * (G.generator a f) x = 0 := by
  simpa [pairing,form,D] using h.apply (fun _ => 1) f

end ChargeLimit.Brascamp.Grid
