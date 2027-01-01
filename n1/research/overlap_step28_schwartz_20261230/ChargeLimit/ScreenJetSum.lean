import ChargeLimit.ScreenJetAlgebra

/-! Sums, adjoints, and scalar multiples of second coefficients. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

namespace Jet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b c d e k : E}

lemma sub (h : Jet f a b c) (j : Jet g d e k) :
    Jet (fun t => f t - g t) (a - d) (b - e) (c - k) := by
  simp only [sub_eq_add_neg]
  exact h.add (j.map (-ContinuousLinearMap.id ℝ E))

lemma smul (r : ℝ) (h : Jet f a b c) :
    Jet (fun t => r • f t) (r • a) (r • b) (r • c) :=
  h.map (r • ContinuousLinearMap.id ℝ E)

lemma adj [StarAddMonoid E] [StarModule ℝ E] [ContinuousStar E]
    (h : Jet f a b c) : Jet (fun t => star (f t)) (star a) (star b) (star c) :=
  h.map (starL' ℝ).toContinuousLinearMap

lemma sum {ι : Type} {s : Finset ι} {F : ι → ℝ → E} {a b c : ι → E}
    (h : ∀ i ∈ s, Jet (F i) (a i) (b i) (c i)) :
    Jet (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (0:E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Jet

end ChargeLimit.Screening
