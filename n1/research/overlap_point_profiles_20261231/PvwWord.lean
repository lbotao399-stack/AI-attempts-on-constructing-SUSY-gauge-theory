import PstPoint
import PstTest
import PegEnd
import HgmPair

/-!
# A positive-time representative of the real-time product on invariant vectors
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
variable {m p : ℕ} {r d : ℝ}

def pairVector {T : Theory} (A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth)
    (r d : ℝ) (W V : T.L) (s t : Site) : T.H :=
  A 2 ![T.star W,V] (euclid (second r d s t))

theorem pair_value (b : Core T) (hk : IsHeat κ) (a : PointField T κ A)
    (hr : 0 < r) (hd : 0 < d) (W V : T.L) (s t : Site)
    {u : T.U.smooth} (hu : Fixed T u) :
    ⟪(u : T.H),pairVector A r d W V s t⟫_ℂ =
      ⟪(T.field W (shift (r • s.x) (κ (r*s.t))) u : T.H),
        (T.field V (shift (r • t.x) (κ (r*t.t))) T.Ω : T.H)⟫_ℂ := by
  rw [pairVector,second_euclid]
  exact split_pair b hk a W V (mul_pos hr hd) (mul_pos hr s.pos) (mul_pos hr t.pos) _ _ _ hu

theorem double_value (b : Fields T) (W V : T.L) (h : Test) (u : T.U.smooth) :
    ⟪(u : T.H),(LatticeDag.Sectors.word (whole T) (SectorMoments.doubleWord T W V h) : T.H)⟫_ℂ =
      ⟪(T.field W h u : T.H),(T.field V h T.Ω : T.H)⟫_ℂ := by
  have a := b.field_star W h (GoT.Deriv.cj h) (GoT.Deriv.cj_apply h) u (T.field V h T.Ω)
  have e : (LatticeDag.Sectors.word (whole T) (SectorMoments.doubleWord T W V h) : T.H) =
      (T.field (T.star W) (GoT.Deriv.cj h) (T.field V h T.Ω) : T.H) := by
    simp [LatticeDag.Sectors.word,SectorMoments.doubleWord,adj,whole]
  rw [e]
  simpa only [inner_conj_symm] using congrArg conj a.symm

#print axioms PointProfiles.pairVector
#print axioms PointProfiles.pair_value
#print axioms PointProfiles.double_value
end PointProfiles
