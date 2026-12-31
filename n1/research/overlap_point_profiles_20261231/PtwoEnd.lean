import PtwoRead

/-!
# The mixed Gram matrix is the Euclidean two point table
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
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}
variable {m p : ℕ} {r d : ℝ}

theorem gram_two (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (P : Probes m p) (W V : Label) :
    SectorMoments.gram (whole M.T) (liftTest κ P r) (M.read W) (M.read V) =
      two G o P r W V := by
  have c := core b.fields b.relativity.spectrum
  unfold SectorMoments.gram two
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪(M.T.field (M.read W) (liftTest κ P r j) M.T.Ω : M.T.H),
      (M.T.field (M.read V) (liftTest κ P r j) M.T.Ω : M.T.H)⟫_ℂ = _
  rw [lift_field c hk P hr j _ b.fields.vacuum_trans,
    lift_field c hk P hr j _ b.fields.vacuum_trans,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left,inner_smul_right,each_pair b hk a hr W V (P.site j i) (P.site j l)]
  exact (mul_assoc _ _ _).symm

#print axioms PointProfiles.gram_two
end PointProfiles
