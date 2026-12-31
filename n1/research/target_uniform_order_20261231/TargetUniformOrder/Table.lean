import TargetUniformOrder.Atlas
import TargetUniformOrder.Extract
import TargetUniformOrder.Filling
import TargetUniformOrder.Sample
import TargetUniformOrder.Refine

/-! A single choice of cutoff indices per period, shared by every eventually bounded probe. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

theorem Atlas.family (D : Atlas) (k j : ℕ) :
    OnFamily (D.K k j) (D.test k j) :=
  ⟨D.supports k j,D.dense k j⟩

def Captures (Q : Atlas) (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) (φ : ℕ → ℕ → ℕ) : Prop :=
  ∀ m k (l : Fin k → Paper.Field) j i,
    (∃ R : ℝ, ∀ᶠ n in atTop, ‖latticeForm c N a β Z l m n (Q.test k j i)‖ ≤ R) →
    CauchySeq (fun n => latticeForm c N a β Z l m (φ m n) (Q.test k j i))

theorem capture (Q : Atlas) (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) :
    ∃ φ : ℕ → ℕ → ℕ, (∀ m, StrictMono (φ m)) ∧ Captures Q c N a β Z φ := by
  let x (m n : ℕ) (i : Probe) :=
    latticeForm c N a β Z i.2.1 m n (Q.test i.1 i.2.2.1 i.2.2.2)
  choose φ hφ hc using fun m => extract (x m)
  exact ⟨φ,hφ,fun m k l j i => hc m ⟨k,l,j,i⟩⟩

theorem UniformBound.restrict {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : ArrayForm X} {K T : Set X} (h : UniformBound A K) (ht : T ⊆ K) :
    UniformBound A T := by
  obtain ⟨C,s,h⟩ := h
  exact ⟨C,s,h.mono fun _ hm => hm.mono fun _ hn f hf =>
    hn f ((show tsupport f ⊆ T from hf).trans ht)⟩

end
end TargetReconstruction.UniformOrder
