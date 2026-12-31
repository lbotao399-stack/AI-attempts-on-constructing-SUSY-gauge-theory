import ChargeLimit.OrderedCriterion

/-! The score is literally a function of the ordered measurements
of orders at most six, even before there is a sector. -/
noncomputable section
open Paper
namespace ChargeLimit.Ordered
open Physical Moment
variable {D E : Data} {n : ℕ}

lemma observe_congr (h : ∀ k ≤ n, Agrees D E k) {A : Moment.Family} (ha : A ∈ words n) :
    observe D ha = observe E ha := by
  have he (p : ℂ × Atom n) : p.2.input.evaluate D = p.2.input.evaluate E := by
    unfold Input.evaluate Input.interior
    rw [p.2.input.grid_agrees (h _ p.2.short)]
  unfold observe Expansion.number
  exact congrArg List.sum (List.map_congr_left fun p _ => congrArg _ (he p))

lemma measurements_eq (B : TestFamily) (h : ∀ k ≤ 6, Agrees D E k) :
    measurements B D = measurements B E :=
  Prod.ext (funext fun _ => funext fun _ => observe_congr h _)
    (funext fun _ => observe_congr h _)

def dataScore (B : TestFamily) (D : Data) : ℝ := defect B (measurements B D)

lemma dataScore_eq (B : TestFamily) {T : QuantumTheory} (h : ∀ k ≤ 6, Agrees D (sector T) k) :
    dataScore B D = statistic B T := congrArg (defect B) (measurements_eq B h)

end ChargeLimit.Ordered
