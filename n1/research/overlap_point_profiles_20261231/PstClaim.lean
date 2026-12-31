import PmvClaim

/-!
# Positive Euclidean sites and a finite family of zero-sum probes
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
variable {T : Theory} {κ : ℝ → Test} {r d : ℝ} {m p : ℕ}

structure Site where
  t : ℝ
  pos : 0 < t
  x : E4
  spatial : x 0 = 0

structure Probes (m p : ℕ) where
  site : Fin m → Fin p → Site
  coeff : Fin m → Fin p → ℂ
  zero : ∀ j, ∑ i, coeff j i = 0

def place (t : ℝ) (x : E4) : E4 := x + t • e0

def first (r : ℝ) (a : Site) : Fin 1 → E4 :=
  fun _ => r • place a.t a.x

def second (r d : ℝ) (a b : Site) : Fin 2 → E4 :=
  Fin.cons (r • place d a.x) (fun _ => r • place (d + (a.t + b.t)) b.x)

def coefficient (r : ℝ) (P : Probes m p) (j : Fin m) (i : Fin p) : ℂ :=
  P.coeff j i * ((r^4 : ℝ) : ℂ)

def weight (r : ℝ) (P : Probes m p) (j : Fin m) (i l : Fin p) : ℂ :=
  conj (coefficient r P j i) * coefficient r P j l

#print axioms PointProfiles.Site
#print axioms PointProfiles.Probes
#print axioms PointProfiles.place
#print axioms PointProfiles.first
#print axioms PointProfiles.second
#print axioms PointProfiles.coefficient
#print axioms PointProfiles.weight
end PointProfiles
