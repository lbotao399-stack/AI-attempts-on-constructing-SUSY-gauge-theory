import SeedJets.Reverse

/-! Only the signed exponential shifts are reversed. The likelihoods, chart cutoffs and frozen factors never occur in denominators. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory WickJets KernelJets
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E} {D L B : ℝ}
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
    {f q : chart → E → ℂ} {P : chart → ℝ} {a : chart → ℂ}

theorem negative (p : Exponent N u D f) : Exponent N u D (fun z => -f z) := by
  refine ⟨p.rate,fun z => (p.smooth z).neg,fun w => (p.measure w).neg,?_⟩
  filter_upwards [p.bounds] with w h z k hk le
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact h z k hk le

theorem shift (p : Exponent N u D f) (hn : 1 ≤ N) :
    KernelJets.Variation N u (expense N Complex.exp 0 * D) (fun _ => 1)
      (fun z w => Complex.exp (f z u - f z w)) := by
  simpa only [Pi.neg_apply,neg_sub_neg] using (negative p).shift hn

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.negative
#print axioms XuGap.SeedJets.shift
