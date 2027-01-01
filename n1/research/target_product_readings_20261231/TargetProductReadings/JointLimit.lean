import TargetProductReadings.ProductPolynomial
import TargetProductReadings.Deduction

/-! Convergence on products implies convergence on all strictly ordered joint tests without changing the sequence. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem ProductTests.windows {o : Ops V} (p : ProductTests G j c R) (E : Euclidean o G) :
    HasWindows G j c R :=
  windows_of_control E (fun _ l _ hb => p.controlled l hb)

theorem ProductTests.limit {o : Ops V} (p : ProductTests G j c R)
    (E : Euclidean o G) (hp : Admissible c R) :
    LatticeLimit G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) :=
  window_limit hp.path (p.windows E).reads E

theorem repeated_limit {f g : ℕ → ℂ} {z : ℂ}
    (hi : ∀ᶠ m in atTop, Tendsto f atTop (𝓝 (g m))) (ho : Tendsto g atTop (𝓝 z)) :
    Tendsto f atTop (𝓝 z) := by
  obtain ⟨m,hm⟩ := hi.exists
  have he : g =ᶠ[atTop] fun _ => g m :=
    hi.mono fun _ h => tendsto_nhds_unique h hm
  have hz : g m = z := tendsto_nhds_unique tendsto_const_nhds (ho.congr' he)
  rwa [hz] at hm

def JointTests (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (f : TestSpace (Sites k)), TimeOrdered f →
    Tendsto (fun n => (R n).form c l f) atTop (𝓝 (target G j l f))

theorem ProductTests.joint {o : Ops V} (p : ProductTests G j c R) (E : Euclidean o G) :
    JointTests G j c R := by
  obtain ⟨S,hS,he⟩ := ((p.windows E).reads.scalar E).converges
  intro k l f hf
  exact repeated_limit (g := fun m => S m k l f) (hS k l f hf) (he k l f hf)

theorem joint_iff_product {o : Ops V} (E : Euclidean o G) :
    JointTests G j c R ↔ ProductTests G j c R :=
  ⟨fun h k l _ hu => h k l _ hu.time,fun p => p.joint E⟩

end
end TargetReconstruction.UniformOrder
