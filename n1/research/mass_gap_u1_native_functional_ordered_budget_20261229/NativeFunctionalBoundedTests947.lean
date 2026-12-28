import XuGap.NativeFunctionalSimultaneous947
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences
namespace XuGap.NativeFunctionalDiagonal947
noncomputable section
open Filter
open scoped Topology

/-- Original Functional normalized separated complex tests are
bounded individually along the same selected A regulator tail.
The bound need not start at one common finite cutoff. -/
theorem bounded_complex_tests (P:ℕ→ℕ→ℂ)
    (hP:∀k,∃C:ℝ,∀ᶠ n in atTop,‖P k n‖≤C):
    ∃δ:ℕ→ℕ,StrictMono δ ∧ ∀k,∃v:ℂ,Tendsto (fun n=>P k (δ n)) atTop (𝓝 v):=by
  apply simultaneous_tests P
  intro k σ hσ
  obtain ⟨C,hC⟩:=hP k
  have hE:∀ᶠ n in atTop,‖P k (σ n)‖≤C:=hσ.tendsto_atTop.eventually hC
  have hB:∃ᶠ n in atTop,P k (σ n)∈Metric.closedBall (0:ℂ) C:=by
    apply hE.frequently.mono
    intro n hn
    simpa [Metric.mem_closedBall,dist_eq_norm] using hn
  obtain ⟨v,_,τ,hτ,hv⟩:=(isCompact_closedBall (0:ℂ) C).tendsto_subseq' hB
  exact ⟨τ,hτ,v,hv⟩

/-- Same original A limits persist under the newly chosen P
diagonal. The input A can be any already selected topology. -/
theorem preserve_A_test {E:Type*} [TopologicalSpace E]
    (A:ℕ→E) (a:E) (δ:ℕ→ℕ) (hδ:StrictMono δ)
    (hA:Tendsto A atTop (𝓝 a)):
    Tendsto (fun n=>A (δ n)) atTop (𝓝 a):=
  hA.comp hδ.tendsto_atTop

end
end XuGap.NativeFunctionalDiagonal947
#print axioms XuGap.NativeFunctionalDiagonal947.bounded_complex_tests
#print axioms XuGap.NativeFunctionalDiagonal947.preserve_A_test

