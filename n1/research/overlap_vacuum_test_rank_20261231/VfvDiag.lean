import VfvClaim
import SorEnd
import SliEnd
import VfpEnd

/-!
# A single diagonal is the squared norm of the lifted vacuum column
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

theorem diagonal (pt : PointClauses S G o) (b : Built S G o M) (hk : IsHeat κ)
    (a : PointField M.T κ A) {f : Probe w} {g : Test} (h : Lift κ f g) (U V : Label) :
    S 2 (pairLabels o U V) (twice 1 f) =
      ⟪(M.T.field (M.read U) (PointProfiles.dilate 1 g) M.T.Ω : M.T.H),
       (M.T.field (M.read V) (PointProfiles.dilate 1 g) M.T.Ω : M.T.H)⟫_ℂ := by
  have e := (two_reading pt zero_lt_one (fun _ : Fin 1 => f) U V).trans
    (gram_exact b hk a (P := fun _ : Fin 1 => f) (g := fun _ => g) (fun _ => h)
      zero_lt_one U V).symm
  simp only [twoTest,SectorMoments.gram,Fin.sum_univ_one] at e
  exact e

theorem weak_zero (pt : PointClauses S G o) (b : Built S G o M) (hk : Kernels κ)
    (a : PointField M.T κ A) (h : Invisible S o V) (w : Window) (u : M.T.H) :
    Vanish w (fun x => ⟪u,atom κ 1 w (M.read V) M.T.Ω x⟫_ℂ) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  intro f
  obtain ⟨g,c⟩ := lifts hk f
  have e := inner_self_eq_zero.mp ((diagonal pt b hk.1 a c V V).symm.trans (h f))
  rw [← field_average b.fields b.relativity.spectrum hk.1 c zero_lt_one
    (M.read V) b.fields.vacuum_trans u,e,inner_zero_right]

#print axioms VacuumTestsFree.diagonal
#print axioms VacuumTestsFree.weak_zero
end VacuumTestsFree
