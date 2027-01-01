import ActualPaperComparedFiniteFamilyRate432

/-! The weaker final RawArray.Comparison.close quantifier from
TargetReconstruction/Statements/Remaining.lean (fixed global Y):
only sufficiently large natural t, then sufficiently large cutoff n,
all admissible mirror choices, and the finite family. This differs from
literal Compared's all-t requirement. Physical rates remain inputs. -/
namespace Paper
open Filter
open scoped Topology BigOperators
noncomputable section

theorem actualPaperRemainingComparisonEventualRate432
    {I:Type*}[Fintype I](Θ:ℕ→Type*)(good:∀n,Θ n→Prop)
    (x:ℕ→I→ℂ)(y:∀t n:ℕ,Θ n→I→ℂ)(r:I→ℕ→ℝ)
    (hLim:∀p,Tendsto (r p) atTop (𝓝 0))
    (hLarge:∀p,∀ᶠ t in atTop,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t):
    ∃ R:ℕ→ℝ,Tendsto R atTop (𝓝 0) ∧
      ∀ᶠ t in atTop,∀ᶠ n in atTop,∀θ:Θ n,good n θ→∀p,‖x n p-y t n θ p‖≤R t:=by
  classical
  refine ⟨fun t=>∑ p:I,|r p t|,?_,?_⟩
  · have h:∀p:I,Tendsto (fun t=>|r p t|) atTop (𝓝 (0:ℝ)):=by
      intro p
      simpa [Real.norm_eq_abs] using (hLim p).norm
    simpa using (tendsto_finsetSum (s:=Finset.univ) (fun p _=>h p))
  · have hh:∀ᶠ t in atTop,∀p,∀ᶠ n in atTop,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t:=
      eventually_all.2 hLarge
    filter_upwards [hh] with t ht
    have hn:∀ᶠ n in atTop,∀p,∀θ:Θ n,good n θ→‖x n p-y t n θ p‖≤r p t:=
      eventually_all.2 ht
    filter_upwards [hn] with n hnp
    intro θ hθ p
    exact (hnp p θ hθ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun p:I=>|r p t|) (fun q _=>abs_nonneg _) (Finset.mem_univ p)))

end
end Paper
#print axioms Paper.actualPaperRemainingComparisonEventualRate432
