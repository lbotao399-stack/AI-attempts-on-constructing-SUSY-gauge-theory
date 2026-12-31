import SectorGap.PlainCutoff
import SectorGap.CutoffFamily

/-! # Ordinary finite readings on the moving right grid -/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.FiniteCell
open ZeroGrid EnergyGrid FromMoments BareRunning.Schedule
variable {s : BareRunning.Schedule}

def OrdinarySamples (L : Listing s.drive) : Prop :=
  ∀ η > 0, ∃ d : Cost, ∀ K ≥ 0, ∀ ε > 0, ∃ I : ℕ,
    ∀ i > 0, ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ γ > 0, ∀ᶠ N in atTop, ∀ k ≤ m N,
      let y := node 0 s.cost (m N) (k+1)
      Real.exp (-(vol s.family i * K)) ≤ L.sizeA i N y →
      γ ≤ Listing.rawRatio s.family i N y →
        Direct d (price η K) ε I s.family y i N

def OrdinaryInputs (s : BareRunning.Schedule) : Prop :=
  ∃ L : Listing s.drive,
    L.Count ∧ L.Relative ∧ L.Small 1 ∧ StripTwist L ∧ OrdinarySamples L

theorem OrdinarySamples.samples {L : Listing s.drive} (h : OrdinarySamples L) :
    Samples L := by
  intro η hη
  obtain ⟨d,v⟩ := h η hη
  refine ⟨d,fun K hK ε he => ?_⟩
  obtain ⟨I,u⟩ := v K hK ε he
  refine ⟨I,fun i hi => ?_⟩
  obtain ⟨m,t,a⟩ := u i hi
  exact ⟨m,t,fun γ hγ => (a γ hγ).mono fun _ b k hk lo g => (b k hk lo g).probe⟩

theorem OrdinaryInputs.inputs (h : OrdinaryInputs s) : Inputs s := by
  obtain ⟨L,c,r,l,w,t⟩ := h
  exact ⟨L,c,r,l,w,t.samples⟩

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.OrdinarySamples.samples
#print axioms SectorGap.FiniteCell.OrdinaryInputs.inputs
