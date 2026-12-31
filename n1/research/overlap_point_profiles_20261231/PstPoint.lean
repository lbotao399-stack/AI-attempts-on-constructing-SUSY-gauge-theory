import PstClaim
import PmvPair

/-!
# The scaled Euclidean points stay strictly inside the two positive tubes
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

theorem location (r t : ℝ) (x : E4) (h : x 0 = 0) (μ : Fin 4) :
    (if μ = 0 then ((r • place t x) 0 : ℂ) * Complex.I else ((r • place t x) μ : ℂ)) =
      Recon.up (r*t) (r • x) μ := by
  by_cases a : μ = 0
  · subst μ; simp [place,e0,Recon.up,h]
  · simp [place,e0,Recon.up,a,Ne.symm a]

theorem first_euclid (r : ℝ) (a : Site) :
    euclid (first r a) = point (r*a.t) (r • a.x) := by
  funext i μ
  exact location _ _ _ a.spatial _

theorem second_euclid (r d : ℝ) (a b : Site) :
    euclid (second r d a b) = pair (r*d) (r*a.t + r*b.t) (r • a.x) (r • b.x) := by
  funext i μ
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [euclid,second,pair,Fin.cons_zero]
    exact location _ _ _ a.spatial _
  · simp only [euclid,second,pair,Fin.cons_succ]
    rw [location _ _ _ b.spatial,mul_add,mul_add]
    exact congrFun (congrFun (point_add (r*d) (r*a.t+r*b.t) (r • b.x)) j) μ

theorem first_mem (hr : 0 < r) (a : Site) : euclid (first r a) ∈ tubeP 1 := by
  rw [first_euclid]
  exact point_mem (mul_pos hr a.pos) _

theorem second_mem (hr : 0 < r) (hd : 0 < d) (a b : Site) :
    euclid (second r d a b) ∈ tubeP 2 := by
  rw [second_euclid]
  exact pair_mem (mul_pos hr hd) (add_pos (mul_pos hr a.pos) (mul_pos hr b.pos)) _ _

#print axioms PointProfiles.location
#print axioms PointProfiles.first_euclid
#print axioms PointProfiles.second_euclid
#print axioms PointProfiles.first_mem
#print axioms PointProfiles.second_mem
end PointProfiles
