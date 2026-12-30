import SectorFourth.Lift
import SectorFourth.Sea

/-! Use a single sequence of changes of field units across all fixed separations and profiles. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit
variable {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

def donorMeans {n : ℕ} (b : Bumps n) (k : ℕ) : Data :=
  ∫ y, WickData samples (donorKernel y) ∂b.law k

theorem donor_means {n : ℕ} (b : Bumps n) (k : ℕ) : donorMeans b k = b.means k := by
  simp only [donorMeans,donor_observe,Bumps.means]

def Schedule (P : Programme) (R' : Renormalization tr') : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ l : ℕ → Lift (P.limit s),
    ∀ n : ℕ, ∃ b : Bumps n, ∀ k, ∃ f : ℕ → Profiles, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ q in atTop, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        dist (((l q).packet (f q)).observe (fun _ v g => R'.corr (s.p i) (s.c N) v g))
          (donorMeans b k) ≤ ε

theorem Schedule.reference (h : Schedule P R') : ReferenceInput P R' := by
  intro s he n
  obtain ⟨l,hl⟩ := h s he
  obtain ⟨b,hb⟩ := hl n
  refine ⟨b, fun k => ?_⟩
  obtain ⟨f,hf⟩ := hb k
  simp only [donor_means] at hf
  exact ⟨fun q => (l q).packet (f q),hf⟩

theorem Schedule.cumulant (h : Schedule P P.R) (hp : Products) (ht : P.Tie)
    (hf : P.FieldOperators) (hl : P.LorentzRestored) : P.CumulantSectors := by
  have near : Near P.tr (Xi.corrA P.R) (Xi.corrA P.R) := by
    intro w _
    simp only [sub_self]
    exact Eventually.of_forall fun _ => tendsto_const_nhds
  exact reference_cumulant hp ht hf hl near h.reference

theorem Schedule.compared {d : Notes P.tr} {z : ℕ → ℕ → Label → Test → ℂ}
    (h : Schedule P d.R) (m : Sea P d z) (hp : Products) (ht : P.Tie)
    (hf : P.FieldOperators) (hl : P.LorentzRestored) : P.CumulantSectors :=
  m.cumulant hp ht hf hl h.reference

#print axioms SectorFourth.donorMeans
#print axioms SectorFourth.donor_means
#print axioms SectorFourth.Schedule
#print axioms SectorFourth.Schedule.reference
#print axioms SectorFourth.Schedule.cumulant
#print axioms SectorFourth.Schedule.compared

end SectorFourth
end
