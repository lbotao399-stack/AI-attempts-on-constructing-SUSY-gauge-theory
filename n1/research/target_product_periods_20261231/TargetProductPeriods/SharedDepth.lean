import TargetProductPeriods.PeriodProducts

/-! Choose one increasing sequence of cutoff depths for every period, arity, label word and compact test bank. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem common_capture (Q : Atlas) (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Captures Q c N a β Z (fun _ => φ) := by
  let x (n : ℕ) (p : ℕ × Probe) :=
    latticeForm c N a β Z p.2.2.1 p.1 n (Q.test p.2.1 p.2.2.2.1 p.2.2.2.2)
  obtain ⟨φ,hφ,hc⟩ := extract x
  exact ⟨φ,hφ,fun m k l j i => hc ⟨m,k,l,j,i⟩⟩

variable {Q : Atlas} {φ : ℕ → ℕ}

theorem Captures.at_periods (h : Captures Q c N a β Z (fun _ => φ)) (hφ : StrictMono φ)
    (l : Fin k → Paper.Field) (r : ℕ)
    (hb : CommonOrder (latticeForm c N a β Z l) (Q.K k r)) :
    ∀ᶠ m in atTop, ∀ f ∈ testsOn (Q.K k r), CauchySeq (fun n =>
      latticeForm c N a β Z l m (φ n) f) := by
  obtain ⟨s,hs⟩ := hb
  filter_upwards [hs] with m hm
  obtain ⟨B,hB,hb⟩ := hm
  apply fill_inner (A := fun m n => latticeForm c N a β Z l m (φ n))
    (s := s) (Q.compact k r).isClosed (Q.family k r)
  · exact ⟨B,hB,hφ.tendsto_atTop.eventually hb⟩
  · intro i
    exact h m k l r i ⟨B * gauge s (Q.test k r i),hb.mono fun _ hn => hn _ (Q.supports k r i)⟩

end
end TargetReconstruction.UniformOrder
