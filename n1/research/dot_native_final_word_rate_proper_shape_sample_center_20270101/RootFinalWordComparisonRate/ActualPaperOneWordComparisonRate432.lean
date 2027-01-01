import ActualPaperRemainingComparisonEventualRate432

/-! The actual final OneArray.WordComparison logical receiver (#2589):
one fixed whole-word W (represented by y), not one field per label and
not within-half multiplicativity. For each finite family and ε>0 choose
one large t and then eventually n, with a supplied actual validity
predicate (u≥0, InPast for every word) and all allowed mirror/pair reads.
No physical WordComparison witness is manufactured. -/
namespace Paper
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actualPaperOneWordComparisonRate432
    {I:Type*}[Fintype I](Θ:ℕ→Type*)(good:∀n,Θ n→Prop)
    (valid:ℕ→ℕ→Prop)
    (x:ℕ→I→ℂ)(y:∀t n:ℕ,Θ n→I→ℂ)(r:I→ℕ→ℝ)
    (hLim:∀p,Tendsto (r p) atTop (𝓝 0))
    (hLarge:∀p,∀ᶠ t in atTop,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t)
    (hValid:∀ᶠ t in atTop,∀ᶠ n in atTop,valid t n):
    ∀ε:ℝ,0<ε→∃t:ℕ,∀ᶠ n in atTop,valid t n ∧
      ∀θ :Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤ε:=by
  obtain ⟨R,hR,hclose⟩:=actualPaperRemainingComparisonEventualRate432 Θ good x y r hLim hLarge
  intro ε hε
  have hsmall0:∀ᶠ z:ℝ in 𝓝 (0:ℝ),z<ε:=Iio_mem_nhds hε
  have hsmall:∀ᶠ t in atTop,R t<ε:=hR.eventually hsmall0
  obtain ⟨t,ht,hs,hv⟩:∃t,(∀ᶠ n in atTop,∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤R t)∧
      R t<ε ∧ (∀ᶠ n in atTop,valid t n):= by
    have h:∀ᶠ t in atTop,(∀ᶠ n in atTop,∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤R t)∧
      R t<ε ∧ (∀ᶠ n in atTop,valid t n):=hclose.and (hsmall.and hValid)
    exact h.exists
  refine ⟨t,?_⟩
  filter_upwards [hv,ht] with n hn hn'
  exact ⟨hn,fun θ hθ p=>(hn' θ hθ p).trans hs.le⟩

end
end Paper
#print axioms Paper.actualPaperOneWordComparisonRate432
