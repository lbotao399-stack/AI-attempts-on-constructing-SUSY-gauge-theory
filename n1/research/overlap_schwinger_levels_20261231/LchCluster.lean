import LchLimit
import ThtEnd
import HgmPair

/-!
# Clustering at every fixed scale in a theory with a unique vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}
open Recon
variable {M : Mixture} {κ : ℝ → Test} {s : ℝ}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem overlap (pt : PointClauses S G o) (b : Built S G o M)
    (hk : IsHeat κ) (a : PointField M.T κ A) {P : Fin m → Probe w} {g : Fin m → Test}
    (h : ∀ j, Lift κ (P j) (g j)) (hr : 0 < r) (hd : w.hi < d) (W V : Label) :
    ⟪(M.T.Ω : M.T.H),packets A P r d (M.read W) (M.read V)⟫_ℂ = twoTest S o P r W V := by
  rw [← invariant_bra b.fields b.relativity.spectrum hk a h hr hd _ _ b.fields.vacuum_trans,
    two_reading pt hr,← gram_exact b hk a h hr]
  exact (SectorMoments.gram_eq (F := whole M.T) b.fields _ _ _).symm

theorem cluster : ClusterClaim := by
  intro S G o M pt b unique m w P r hr W V
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors M.T (PointProfiles.core b.fields b.relativity.spectrum) κ hk.1
  choose g h using fun j => lifts hk (P j)
  have hd : w.hi < w.hi + 1 := lt_add_one _
  apply shifted_limit pt b hk.1 a hr hd P W V
  have t := (HeatLimit.single b.fields b.relativity.spectrum unique hk.1
    (packets A P r (w.hi+1) (M.read W) (M.read V))).norm.pow 2
  rw [norm_smul,b.fields.vacuum_norm,mul_one,overlap pt b hk.1 a h hr hd] at t
  exact t

#print axioms LevelReadings.overlap
#print axioms LevelReadings.cluster
end LevelReadings
