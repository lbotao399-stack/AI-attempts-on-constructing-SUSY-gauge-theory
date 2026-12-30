import ThtClaim
import Recon.Stmt.Swap

/-!
# Real-time representatives of Euclidean points on a translation-invariant vector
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

def shift (x : E4) (g : Test) : Test := SchwartzMap.compSubConstCLM ℂ x g

def point (t : ℝ) (x : E4) : Fin 1 → Fin 4 → ℂ := fun _ => up t x

def pair (t s : ℝ) (x y : E4) : Fin 2 → Fin 4 → ℂ :=
  Fin.cons (up t x) (upAll t (point s y))

def SingleClaim : Prop :=
  ∀ {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth},
    Core T → IsHeat κ → PointField T κ A → ∀ (V : T.L) {t}, 0 < t → ∀ x : E4,
    (A 1 (fun _ => V) (point t x) : T.H) = (T.field V (shift x (κ t)) T.Ω : T.H)

def PairClaim : Prop :=
  ∀ {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth},
    Core T → IsHeat κ → PointField T κ A → ∀ (W V : T.L) {d s t : ℝ}, 0 < d → 0 < s → 0 < t →
      ∀ (x y : E4) (u : T.U.smooth), Fixed T u →
      ⟪(u : T.H),(A 2 ![T.star W,V] (pair d (s+t) x y) : T.H)⟫_ℂ =
        ⟪(T.field W (shift x (κ s)) u : T.H),(T.field V (shift y (κ t)) T.Ω : T.H)⟫_ℂ

#print axioms PointProfiles.shift
#print axioms PointProfiles.point
#print axioms PointProfiles.pair
#print axioms PointProfiles.SingleClaim
#print axioms PointProfiles.PairClaim
end PointProfiles
