import XuGap.NativeFunctionalBoundedTests947
import Mathlib.Tactic.Choose
namespace XuGap.NativeFunctionalDiagonal947
noncomputable section
open Filter
open scoped Topology

/-- Original Functional order: at each selected A physical period,
first select a cutoff subtrajectory preserving that period's A
limits. Only after this take a subsequence of the selected A
periods. A uniform bound across periods on the normalized P
tests is explicit, not inferred from arbitrary period-dependent
constants. -/
theorem ordered_cutoff_period_selection
    (P A:ℕ→ℕ→ℕ→ℂ) (Ac:ℕ→ℕ→ℂ) (Af:ℕ→ℂ)
    (hAc:∀p k,Tendsto (fun n=>A p k n) atTop (𝓝 (Ac p k)))
    (hAf:∀k,Tendsto (fun p=>Ac p k) atTop (𝓝 (Af k)))
    (hP:∀k,∃C:ℝ,∀p,∀ᶠ n in atTop,‖P p k n‖≤C):
    ∃δ:ℕ→ℕ→ℕ, ∃Pc:ℕ→ℕ→ℂ, ∃σ:ℕ→ℕ,∃Pf:ℕ→ℂ,
      (∀p,StrictMono (δ p)) ∧ StrictMono σ ∧
      (∀p k,Tendsto (fun n=>P p k (δ p n)) atTop (𝓝 (Pc p k))) ∧
      (∀p k,Tendsto (fun n=>A p k (δ p n)) atTop (𝓝 (Ac p k))) ∧
      (∀k,Tendsto (fun p=>Pc (σ p) k) atTop (𝓝 (Pf k))) ∧
      (∀k,Tendsto (fun p=>Ac (σ p) k) atTop (𝓝 (Af k))) := by
  classical
  have hsel:∀p,∃δ:ℕ→ℕ,StrictMono δ ∧ ∀k,∃v:ℂ,
      Tendsto (fun n=>P p k (δ n)) atTop (𝓝 v):=by
    intro p
    apply bounded_complex_tests (P p)
    intro k
    obtain ⟨C,hC⟩:=hP k
    exact ⟨C,hC p⟩
  choose δ hδ hpc using hsel
  choose Pc hPc using hpc
  have hB:∀k,∃C:ℝ,∀ᶠ p in atTop,‖Pc p k‖≤C:=by
    intro k
    obtain ⟨C,hC⟩:=hP k
    refine ⟨C,Eventually.of_forall ?_⟩
    intro p
    have hE:∀ᶠ n in atTop,‖P p k (δ p n)‖≤C:=(hδ p).tendsto_atTop.eventually (hC p)
    have hball:∀ᶠ n in atTop,P p k (δ p n)∈Metric.closedBall (0:ℂ) C:=by
      apply hE.mono
      intro n hn
      simpa [Metric.mem_closedBall,dist_eq_norm] using hn
    have hc:Pc p k∈Metric.closedBall (0:ℂ) C:=
      Metric.isClosed_closedBall.mem_of_tendsto (hPc p k) hball
    simpa [Metric.mem_closedBall,dist_eq_norm] using hc
  obtain ⟨σ,hσ,hPf⟩:=bounded_complex_tests (fun k p=>Pc p k) hB
  choose Pf hpf using hPf
  exact ⟨δ,Pc,σ,Pf,hδ,hσ,hPc,
    (fun p k=>preserve_A_test (A p k) (Ac p k) (δ p) (hδ p) (hAc p k)),
    hpf,(fun k=>preserve_A_test (fun p=>Ac p k) (Af k) σ hσ (hAf k))⟩

end
end XuGap.NativeFunctionalDiagonal947
#print axioms XuGap.NativeFunctionalDiagonal947.ordered_cutoff_period_selection

