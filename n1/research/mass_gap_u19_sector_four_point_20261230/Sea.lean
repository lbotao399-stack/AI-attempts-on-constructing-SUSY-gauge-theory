import SectorFourth.Reference

/-! A mass-zero short-distance estimate suffices with the ordered graph's genuine sea-mass comparison. -/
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
open LatticeDag.Compact

structure Sea (P : Programme) (d : Notes P.tr) (z : ℕ → ℕ → Label → Test → ℂ) : Prop where
  nonzero : ∀ i N, vac P.tr i N ≠ 0
  reference : ∀ i N, vac (massless P.tr) i N ≠ 0
  span : Submodule.span ℂ d.G = ⊤
  scalar : ∀ i N V (c : ℂ) f, z i N V (c • f) = c * z i N V f
  scalar0 : ∀ i N V (c : ℂ) f, d.z i N V (c • f) = c * d.z i N V f
  compare : MassComparison P.R z d
  bounded : WordsBounded (massless P.tr) d.G (wordVal d.R d.z)

variable {d : Notes P.tr} {z : ℕ → ℕ → Label → Test → ℂ}

theorem Sea.near (h : Sea P d z) :
    Near P.tr (Xi.corrA P.R) (Xi.corrA d.R) :=
  near_massZero h.nonzero h.reference h.span h.scalar h.scalar0 h.compare h.bounded

theorem Sea.equiv (h : Sea P d z) : ShortDistanceInput P ↔ ReferenceInput P d.R :=
  transfer h.near

theorem Sea.cumulant (h : Sea P d z) (hp : Products)
    (ht : P.Tie) (hf : P.FieldOperators) (hl : P.LorentzRestored)
    (hu : ReferenceInput P d.R) : P.CumulantSectors :=
  reference_cumulant hp ht hf hl h.near hu

#print axioms SectorFourth.Sea
#print axioms SectorFourth.Sea.near
#print axioms SectorFourth.Sea.equiv
#print axioms SectorFourth.Sea.cumulant

end SectorFourth
end
