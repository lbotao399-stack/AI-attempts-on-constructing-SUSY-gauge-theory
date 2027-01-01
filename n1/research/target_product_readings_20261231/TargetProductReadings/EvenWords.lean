import TargetProductReadings.OddFine
import TargetProductReadings.OddContinuum
import TargetProductReadings.PhysicalReads

/-! No estimates are needed for odd words or the empty word. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

def EvenWords (q : ℕ) (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ k, q ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 → ∀ b : Factors k, Cuts b →
    Tendsto (fun n => physicalWord (R n) c l (fun i => b i)) atTop
      (𝓝 (target G j l (Boundary.tensor b)))

theorem PhysicalTests.even (h : PhysicalTests G j c R) (q : ℕ) : EvenWords q G j c R :=
  fun _ _ _ _ _ hb => h _ _ _ hb

theorem physical_iff_even (hc : IsCutoff c) (E : Euclidean o G) (H : TargetLabels o o' j) :
    PhysicalTests G j c R ↔ EvenWords 1 G j c R := by
  refine ⟨fun h => h.even 1,fun h k l b hb => ?_⟩
  rcases k with _ | k
  · simp only [empty_word _ hc,empty_target E]
    exact tendsto_const_nhds
  by_cases hw : wordSign l = 1
  · exact h _ (Nat.succ_pos _) l hw b hb
  simp only [odd_physical _ _ _ hw,odd_target E H hw hb.time]
  exact tendsto_const_nhds

theorem joint_iff_even (hp : Admissible c R) (E : Euclidean o G)
    (H : TargetLabels o o' j) :
    JointTests G j c R ↔ EvenWords 1 G j c R :=
  (joint_iff_product E).trans ((product_iff_physical hp).trans
    (physical_iff_even hp.cutoff E H))

theorem even_iff (E : Euclidean o G) (H : TargetLabels o o' j) :
    (∃ (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
      (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ), LatticeLimit G j c N a β Z) ↔
    ∃ R : ℕ → Regulator, Admissible c R ∧ EvenWords 1 G j c R := by
  rw [product_iff E]
  exact exists_congr fun R => and_congr_right fun hp => (product_iff_physical hp).trans
    (physical_iff_even hp.cutoff E H)

end
end TargetReconstruction.UniformOrder
