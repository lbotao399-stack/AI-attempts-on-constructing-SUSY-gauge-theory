import SharedScale

/-!
# A single advancing cutoff for countably many observables with different onsets
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}

open Filter Topology

theorem common_subsequence {ι X : Type*} [Countable ι]
    [TopologicalSpace X] [FirstCountableTopology X]
    (f : ι → ℕ → X) (s : ι → Set X) (hs : ∀ i, IsCompact (s i))
    (b : ∀ i, ∀ᶠ j in atTop, f i j ∈ s i) :
    ∃ (g : ι → X) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, g i ∈ s i ∧
      Tendsto (fun j => f i (φ j)) atTop (𝓝 (g i)) := by
  classical
  choose t ht using fun i => (b i).exists
  let u (j : ℕ) (i : ι) := if f i j ∈ s i then f i j else f i (t i)
  have good (j : ℕ) : u j ∈ {x : ι → X | ∀ i, x i ∈ s i} := by
    intro i
    unfold u
    split
    · assumption
    · exact ht i
  obtain ⟨g,a,φ,p,h⟩ := (isCompact_pi_infinite (X:=fun _ : ι => X) hs).tendsto_subseq good
  refine ⟨g,φ,p,fun i => ⟨a i,?_⟩⟩
  apply (tendsto_pi_nhds.mp h i).congr'
  filter_upwards [p.tendsto_atTop.eventually (b i)] with j e
  exact if_pos e

theorem ordered_selection {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → ℕ → X) (s : Set X) (hs : IsCompact s)
    (b : ∀ i, ∀ᶠ j in atTop, f i j ∈ s) :
    ∃ (g : ℕ → X) (y : X) (φ ψ : ℕ → ℕ), StrictMono φ ∧ StrictMono ψ ∧
      (∀ i, g i ∈ s ∧ Tendsto (fun j => f i (φ j)) atTop (𝓝 (g i))) ∧
      y ∈ s ∧ Tendsto (fun i => g (ψ i)) atTop (𝓝 y) := by
  obtain ⟨g,φ,p,h⟩ := common_subsequence f (fun _ => s) (fun _ => hs) b
  obtain ⟨y,a,ψ,q,l⟩ := hs.tendsto_subseq (fun i => (h i).1)
  exact ⟨g,y,φ,ψ,p,q,h,a,l⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.common_subsequence
#print axioms XuGap.MagneticGrid.ordered_selection
