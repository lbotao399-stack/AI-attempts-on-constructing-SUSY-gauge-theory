import SectorRunning.Nodes
import SectorFourth.Sea

/-! Transfer the two distances without changing the selected mixture or its sectors. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit

def Paired (P : Programme) (R' : Renormalization tr') : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ B : Batch (P.limit s),
    ∀ (j : Index) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      dist ((B.sample n j).values (fun _ v f => R'.corr (s.p i) (s.c N) v f)) (aim j) ≤ ε

theorem paired_iff (h : Near P.tr (Xi.corrA P.R) (Xi.corrA R')) :
    RunningInput P ↔ Paired P R' := by
  have he (s : Selection P.R) (B : Batch (P.limit s)) :
      Grid s B ↔ Grid (referenceSelection s h) B := by
    rw [grid_iff_fits,grid_iff_fits]
    rfl
  constructor
  · intro u s hg
    obtain ⟨b,hb⟩ := u s hg
    exact ⟨b,(he s b).mp hb⟩
  · intro u s hg
    obtain ⟨b,hb⟩ := u s hg
    exact ⟨b,(he s b).mpr hb⟩

theorem compared (ha : Approximation) (hp : TwoPoint) (hc : Products)
    (ht : P.Tie) (hf : P.FieldOperators) (hl : P.LorentzRestored)
    (h : Near P.tr (Xi.corrA P.R) (Xi.corrA R'))
    (hu : Paired P R') (hv : ReferenceInput P R') : P.NonfreeSectors :=
  both ha hp hc ht hf hl ((paired_iff h).mpr hu) ((transfer h).mpr hv)

theorem massless_reference {d : Notes P.tr} {z : ℕ → ℕ → Label → Test → ℂ}
    (ha : Approximation) (hp : TwoPoint) (hc : Products)
    (ht : P.Tie) (hf : P.FieldOperators) (hl : P.LorentzRestored)
    (h : Sea P d z) (hu : Paired P d.R) (hv : ReferenceInput P d.R) : P.NonfreeSectors :=
  compared ha hp hc ht hf hl h.near hu hv

#print axioms SectorRunning.Paired
#print axioms SectorRunning.paired_iff
#print axioms SectorRunning.compared
#print axioms SectorRunning.massless_reference

end SectorRunning
end
