import ActualPaperComparedFiniteFamilyRate432

/-! The literal Compared quantifier requires all natural comparison scales t.
An eventual large-t rate suffices only after supplying finite eventual bounds
for each exceptional small t, with the same global auxiliary family. -/
namespace Paper
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actualPaperComparedFiniteExceptionalScales432
    {I:Type*}[Fintype I](Θ:ℕ→Type*)(good:∀n,Θ n→Prop)
    (x:ℕ→I→ℂ)(y:∀t n:ℕ,Θ n→I→ℂ)(r:I→ℕ→ℝ)
    (hLim:∀p,Tendsto (r p) atTop (𝓝 0))
    (hLarge:∀p,∀ᶠ t in atTop,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t)
    (hFinite:∀p t,∃b:ℝ,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤b):
    ∃ R:ℕ→ℝ,Tendsto R atTop (𝓝 0) ∧
      ∀t,∀ᶠ n in atTop,∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤R t:=by
  classical
  have hh:∀ᶠ t in atTop,∀p,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t:=
    eventually_all.2 hLarge
  obtain ⟨T,hT⟩:=eventually_atTop.1 hh
  let r0: I→ℕ→ℝ:=fun p t=>if T≤t then r p t else Classical.choose (hFinite p t)
  have h0Lim:∀p,Tendsto (r0 p) atTop (𝓝 0):=by
    intro p
    apply (hLim p).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    simp only [r0,if_pos ht]
  have h0Bound:∀p t,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r0 p t:=by
    intro p t
    by_cases ht:T≤t
    · simpa only [r0,if_pos ht] using hT t ht p
    · simpa only [r0,if_neg ht] using (Classical.choose_spec (hFinite p t))
  exact actualPaperComparedFiniteFamilyRate432 Θ good x y r0 h0Lim h0Bound

end
end Paper
#print axioms Paper.actualPaperComparedFiniteExceptionalScales432
