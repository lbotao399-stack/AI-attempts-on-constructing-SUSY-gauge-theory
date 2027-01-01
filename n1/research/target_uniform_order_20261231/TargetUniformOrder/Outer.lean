import TargetUniformOrder.Exchange
import TargetUniformOrder.Inner

/-! The two prescribed limits for one ordered test, without a supplied limit functional. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem Scalar.single (h : Scalar G j c N a β Z) (l : Fin k → Paper.Field)
    (f : TestSpace (Sites k)) (hf : TimeOrdered f) :
    ∃ S : ℕ → ℂ, (∀ᶠ m in atTop,
      Tendsto (fun n => latticeForm c N a β Z l m n f) atTop (𝓝 (S m))) ∧
    Tendsto S atTop (𝓝 (∫ y : Sites k, f y * (∏ i, timeFactor (l i)) *
      G k y fun i => j (TargetReconstruction.unit (l i)))) := by
  obtain ⟨b,T,D,p,q,C,hD,hd,he,hE,hm⟩ := h k l (tsupport f) hf.1 hf.2
  let g := transformed (chart (Sites k)) f
  let S := fun m => ∫ ξ, T m ξ * g ξ
  have hi : ∀ᶠ m in atTop, AEStronglyMeasurable (T m) ∧
      Tendsto (fun n => latticeForm c N a β Z l m n f) atTop (𝓝 (S m)) := by
    filter_upwards [hm] with m h'
    obtain ⟨hn,B,_,hb⟩ := h'
    exact inner_read m (b m) hn hb f (Subset.rfl)
  refine ⟨S,hi.mono fun _ h' => h'.2,?_⟩
  rw [← reassemble l hd f (Subset.rfl),← continuum_read hD f]
  exact response_limit he (hi.mono fun _ h' => h'.1) hE g

end
end TargetReconstruction.UniformOrder
