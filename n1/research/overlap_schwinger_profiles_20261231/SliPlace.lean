import SliClaim
import SkrPlant
import PstPoint

/-!
# Time shifts, support and the positive tube
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window} {f : Probe w} {g : Test}

theorem first_exact (r : ℝ) (f : Probe w) {x : E4} (hx : x ∈ tsupport f.f) :
    first r (site w x) = lone r x := by
  funext i
  change r • (space x + clock w x • e0) = r • x
  rw [space,clock_eq f hx,sub_add_cancel]

theorem gap (hd : w.hi < d) (x : E4) : 0 < d - clock w x :=
  sub_pos.mpr ((clock_le w x).trans_lt hd)

theorem second_exact (r d : ℝ) (f : Probe w) {x y : E4} (hx : x ∈ tsupport f.f)
    (hy : y ∈ tsupport f.f) :
    second r (d - clock w x) (site w x) (site w y) = pairAt r d x y := by
  have e : d - x 0 + (x 0 + y 0) = d + y 0 := by ring
  funext i
  fin_cases i
  · change r • (space x + (d - clock w x) • e0) = r • (FieldNodes.flip x + d • e0)
    rw [clock_eq f hx,space,FieldNodes.flip,sub_smul,two_mul,add_smul]
    congr 1
    abel
  change r • (space y + (d - clock w x + (clock w x + clock w y)) • e0) = r • (y + d • e0)
  rw [clock_eq f hx,clock_eq f hy,e,space,add_smul]
  congr 1
  abel

theorem positive_cont (r d : ℝ) (w : Window) :
    Continuous fun z : E4 × E4 =>
      euclid (second r (d - clock w z.1) (site w z.1) (site w z.2)) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  have hc := clock_cont w
  have hs := space_cont
  refine Fin.cases ?_ (fun j => ?_) i <;> by_cases h : μ = 0 <;>
    simp only [second_euclid,PointProfiles.pair,site,Fin.cons_zero,Fin.cons_succ,
      upAll,PointProfiles.point,Recon.up,h,if_true,if_false] <;> fun_prop

theorem positive_tube (hr : 0 < r) (hd : w.hi < d) (x y : E4) :
    euclid (second r (d - clock w x) (site w x) (site w y)) ∈ tubeP 2 :=
  second_mem hr (gap hd x) _ _

#print axioms SmoothProfiles.first_exact
#print axioms SmoothProfiles.gap
#print axioms SmoothProfiles.second_exact
#print axioms SmoothProfiles.positive_cont
#print axioms SmoothProfiles.positive_tube
end SmoothProfiles
