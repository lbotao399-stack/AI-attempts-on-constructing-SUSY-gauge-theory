import PmvSwap
import Recon.Proof.HeatSymm
import Recon.Proof.Damping

/-!
# On an invariant vector only the cone symbol of the test matters
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

theorem cone (b : Core T) (hk : IsHeat κ) (V : T.L) {v : T.U.smooth} (p : Fixed T v)
    {f g : Test} (e : ∀ q ∈ forwardCone, PoincareRep.symbol f q = PoincareRep.symbol g q) :
    (T.field V f v : T.H) = (T.field V g v : T.H) := by
  obtain ⟨β,hβ,hκ⟩ := hk
  have q := (damping T.H T.U b.spectrum β κ hβ hκ).2
  refine tendsto_nhds_unique_of_eventuallyEq (q (T.field V f v)) (q (T.field V g v)) ?_
  filter_upwards with t
  rw [exchange b.laws V p (κ t) f,exchange b.laws V p (κ t) g]
  exact smear_eq_of_cone T.U b.spectrum _ _ e _

#print axioms PointProfiles.cone
end PointProfiles
