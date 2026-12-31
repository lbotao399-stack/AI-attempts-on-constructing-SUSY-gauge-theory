import VfvFlat
import LrfEnd
import Recon.Compose.Points

/-!
# The vacuum component and positive heat shifts of the constant vector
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

theorem positive_mem (h : 0 < x 0) : euclid (fun _ : Fin 1 => x) ∈ tubeP 1 :=
  Recon.euclid_memP ⟨fun i j e => (by omega : False).elim,fun _ => h⟩

theorem expectation (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (V : Label) (hx : 0 < x 0) :
    ⟪(M.T.Ω : M.T.H),atOne (M := M) A V x⟫_ℂ = G 1 (fun _ => x) (fun _ => V) := by
  let l : Fin 0 → E4 := Fin.elim0
  let f : Fin 0 → Label := Fin.elim0
  have e := joint b hk a f (fun _ => V) l (fun _ => x)
    (Recon.euclid_memP ⟨fun i => i.elim0,fun i => i.elim0⟩) (positive_mem hx)
  have ex : joined l (fun _ : Fin 1 => x) = fun _ => x := by
    funext i
    rw [show i = 0 by omega]
    rfl
  have ef : PointProfiles.labels o f (fun _ : Fin 1 => V) = fun _ => V := by
    funext i
    rw [show i = 0 by omega]
    rfl
  rw [a.zero,ex,ef] at e
  exact e

theorem shift_one (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (V : Label) (hx : 0 < x 0) {t : ℝ} (ht : 0 < t) :
    Band.smear M.T.U (κ t) (atOne (M := M) A V x) =
      atOne (M := M) A V (x + t • e0) := by
  have e : upAll t (euclid (fun _ : Fin 1 => x)) = euclid (fun _ => x + t • e0) := by
    funext j μ
    by_cases h : μ = 0
    · simp [upAll,euclid,h,e0,add_mul]
    · simp [upAll,euclid,h,e0]
  unfold atOne
  rw [Recon.Pairing.heatPoints (PointProfiles.core b.fields b.relativity.spectrum) hk a _
    (positive_mem hx) ht,e]

#print axioms VacuumTestsFree.positive_mem
#print axioms VacuumTestsFree.expectation
#print axioms VacuumTestsFree.shift_one
end VacuumTestsFree
