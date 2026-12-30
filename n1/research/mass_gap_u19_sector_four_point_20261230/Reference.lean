import SectorFourth.Bridge
import SectorFourth.Comparison

/-! The same matter labels at the reference trajectory and the residual lattice. -/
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

theorem reference_grid {M : Mixture} (s : Selection R)
    (h : Near tr (Xi.corrA R) (Xi.corrA R')) (p : ℕ → Packet M) (c : Data) :
    GridLimit s p c ↔ GridLimit (referenceSelection s h) p c := by
  rw [grid_iff,grid_iff]
  rfl

def ReferenceInput (P : Programme) (R' : Renormalization tr') : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n : ℕ, ∃ b : Bumps n,
    ∀ k, ∃ p : ℕ → Packet (P.limit s),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        dist ((p q).observe (fun _ v f => R'.corr (s.p i) (s.c N) v f)) (b.means k) ≤ ε

theorem transfer (h : Near P.tr (Xi.corrA P.R) (Xi.corrA R')) :
    ShortDistanceInput P ↔ ReferenceInput P R' := by
  constructor
  · intro u s he n
    obtain ⟨b,hb⟩ := u s he n
    refine ⟨b,fun k => ?_⟩
    obtain ⟨p,hp⟩ := hb k
    exact ⟨p,(reference_grid s h p _).mp hp⟩
  · intro u s he n
    obtain ⟨b,hb⟩ := u s he n
    refine ⟨b,fun k => ?_⟩
    obtain ⟨p,hp⟩ := hb k
    exact ⟨p,(reference_grid s h p _).mpr hp⟩

theorem reference_cumulant (hp : Products) (ht : P.Tie) (hf : P.FieldOperators)
    (hl : P.LorentzRestored) (h : Near P.tr (Xi.corrA P.R) (Xi.corrA R'))
    (hu : ReferenceInput P R') : P.CumulantSectors :=
  grid_cumulant hp ht hf hl ((transfer h).mpr hu)

#print axioms SectorFourth.reference_grid
#print axioms SectorFourth.ReferenceInput
#print axioms SectorFourth.transfer
#print axioms SectorFourth.reference_cumulant

end SectorFourth
end
