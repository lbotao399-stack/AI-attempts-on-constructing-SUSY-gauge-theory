import PtwoClaim
import PegEnd
import PstPoint
import PstTest

/-!
# Evaluating each entry of the two point table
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

theorem pair_labels (o : Ops) (W V : Label) :
    labels o (fun _ : Fin 1 => W) (fun _ : Fin 1 => V) = pairLabels o W V := by
  funext i
  fin_cases i <;> rfl

theorem one_field (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (V : Label) (s : Site) :
    (M.T.field (M.read V) (shift (r • s.x) (κ (r*s.t))) M.T.Ω : M.T.H) =
      (A 1 (M.read ∘ (fun _ => V)) (euclid (first r s)) : M.T.H) := by
  rw [first_euclid]
  exact (single (core b.fields b.relativity.spectrum) hk a _ (mul_pos hr s.pos) _).symm

theorem each_pair (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (W V : Label) (s t : Site) :
    ⟪(M.T.field (M.read W) (shift (r • s.x) (κ (r*s.t))) M.T.Ω : M.T.H),
      (M.T.field (M.read V) (shift (r • t.x) (κ (r*t.t))) M.T.Ω : M.T.H)⟫_ℂ =
      G 2 (joined (first r s) (first r t)) (pairLabels o W V) := by
  rw [one_field b hk a hr W s,one_field b hk a hr V t,← pair_labels]
  exact joint b hk a _ _ _ _ (first_mem hr _) (first_mem hr _)

#print axioms PointProfiles.pair_labels
#print axioms PointProfiles.one_field
#print axioms PointProfiles.each_pair
end PointProfiles
