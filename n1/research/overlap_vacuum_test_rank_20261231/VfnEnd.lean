import VfnPair

/-!
# All smooth positive-time zero-integral diagonals detect exactly the centered null labels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open Recon PointProfiles
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem recognize : RecognizeClaim := by
  intro S G o M pt tr rot rf b uniq V c
  obtain ⟨κ,hk⟩ := kernels
  obtain ⟨A,a,_⟩ := allPointVectors M.T (PointProfiles.core b.fields b.relativity.spectrum) κ hk.1
  constructor
  · intro h
    exact reflect_null rf b (first_null pt rot b (pair_zero tr b hk.1 a
      (one_zero pt b uniq hk a c h)))
  intro h w f
  rw [← b.ker,LinearMap.mem_ker] at h
  obtain ⟨g,e⟩ := lifts hk f
  rw [diagonal pt b hk.1 a e,h]
  simp

#print axioms VacuumTestsFree.recognize
end VacuumTestsFree
