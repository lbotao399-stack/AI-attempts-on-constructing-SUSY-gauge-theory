import TargetBareClover.Wedge

/-! Both scalar labels, with the target's constant term, inside the actual bare algebra. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetFree

def bilinear (b : Bool) : Bare :=
  (if b then 2 else -2 : ℂ) • spinPair (chirality b) - 6 • 1

theorem read_bilinear (U : Links) (b : Bool) :
    evaluate U (bilinear b) = (if b then 2 else -2 : ℂ) •
      (∑ a, wedge b a) - 6 • (1 : Gluinos) := by
  simp only [bilinear,map_sub,map_smul,read_wedge,map_nsmul,map_one]

theorem exact_bilinear {n : ℕ+} (x : Lattice n) (U : GaugeField (n*2)) (b : Bool) :
    bareField x U (bilinear b) = latticeField x U (.bilinear b) := by
  rw [chiral_read,← atSite_eq,← atSite_eq]
  simp only [bilinear,map_sub,map_smul,map_nsmul,map_one]

theorem turn_bilinear (M : Mat) (A B : SL2) (U V : Links) (b : Bool) :
    turnGluinos M (liftSpin A B) (evaluate V (bilinear b)) =
      evaluate U (bilinear b) := by
  simp only [read_bilinear,map_sub,map_smul,map_sum,turn_wedge,map_nsmul,map_one]

theorem reflect_bilinear {τ : Gluinos →ₛₗ[starRingEnd ℂ] Gluinos} (h : IsAdjoint τ)
    (U V : Links) (b : Bool) :
    τ (evaluate V (bilinear b)) = evaluate U (bilinear (!b)) := by
  simp only [read_bilinear,map_sub,map_nsmul,h.one,map_smulₛₗ,map_sum,mirror_wedge h,
    Finset.sum_neg_distrib]
  cases b <;> simp [map_ofNat]

end
end TargetBareClover

#print axioms TargetBareClover.bilinear
#print axioms TargetBareClover.read_bilinear
#print axioms TargetBareClover.exact_bilinear
#print axioms TargetBareClover.turn_bilinear
#print axioms TargetBareClover.reflect_bilinear
