import SorOrder
import SorCoords

/-!
# The adjoint on the first two slots reverses their order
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
variable {r d : ℝ} {w : Window} {m : ℕ}

theorem two_product (hr : 0 < r) (f : Probe w) (x y : E4) :
    (∏ j, twice r f j (joined (lone r x) (lone r y) j)) = conj (f.f x) * f.f y := by
  rw [positions_two,Fin.prod_univ_two]
  change move r 0 (FieldNodes.theta f.f) (r • FieldNodes.flip x) * move r 0 f.f (r • y) = _
  simpa only [zero_smul,add_zero] using congrArg₂ (· * ·)
    (move_reflect hr 0 f.f x) (move_eval hr 0 f.f y)

theorem four_product (hr : 0 < r) (d : ℝ) (f g : Probe w) (x y u v : E4) :
    (∏ j, timesFour r d f g j (joined (pairAt r d x y) (pairAt r d u v) j)) =
      conj (f.f y) * f.f x * conj (g.f u) * g.f v := by
  rw [positions_four,Fin.prod_univ_four]
  change move r (-d) (FieldNodes.theta f.f) (r • (FieldNodes.flip y + (-d) • e0)) *
    move r (-d) f.f (r • (x + (-d) • e0)) *
    move r d (FieldNodes.theta g.f) (r • (FieldNodes.flip u + d • e0)) *
    move r d g.f (r • (v + d • e0)) = _
  rw [move_reflect hr,move_eval hr,move_reflect hr,move_eval hr]

#print axioms SmoothProfiles.two_product
#print axioms SmoothProfiles.four_product
end SmoothProfiles
