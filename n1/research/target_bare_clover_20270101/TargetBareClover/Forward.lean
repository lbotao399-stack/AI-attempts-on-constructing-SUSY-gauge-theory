import TargetBareClover.Reference
import TargetBareClover.Fine

/-! The forward bare map gives the literal lattice insertion, including every seam. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetFree
variable {n : ℕ+}

def forward : Field → Bare
  | .bilinear b => bilinear b
  | .strength i j α => rooted i j α true true

theorem site_evaluation (x : Lattice n) (U : GaugeField (n*2)) (v : Bare) :
    bareField x U v = seenGluinos x (evaluate (seenLinks x U) v) := rfl

theorem center_psi (x : Lattice n) (i : Fin 4) (a : Fin 3) :
    seenGluinos x (bareGluino (0,i,a)) = gluino (x,i,a) :=
  letter_eq x (fun _ => 1) i a

theorem literal (x : Lattice n) (U : GaugeField (n*2)) (l : Field) :
    bareField x U (forward l) = latticeField x U l := by
  cases l with
  | bilinear b => exact exact_bilinear x U b
  | strength i j α =>
      rw [forward,site_evaluation,read_rooted]
      simp only [map_sum,map_smul,center_psi,literal_colour,latticeField]

theorem strength_on_site (x : Lattice n) (U : GaugeField (n*2)) (i j α : Fin 4) :
    bareField x U (strength i j α) =
      ∑ a, clover (seenLinks x U) i j a • gluino (x,α,a) := by
  rw [site_evaluation,read_strength]
  simp only [map_sum,map_smul,center_psi]

theorem exact_difference (x : Lattice n) (U : GaugeField (n*2)) (i j α : Fin 4) :
    latticeField x U (.strength i j α) - bareField x U (strength i j α) =
      ∑ a, (fieldStrength U x i j a - clover (seenLinks x U) i j a) •
        gluino (x,α,a) := by
  simp only [latticeField,strength_on_site,sub_smul,Finset.sum_sub_distrib]

end
end TargetBareClover

#print axioms TargetBareClover.forward
#print axioms TargetBareClover.site_evaluation
#print axioms TargetBareClover.center_psi
#print axioms TargetBareClover.literal
#print axioms TargetBareClover.strength_on_site
#print axioms TargetBareClover.exact_difference
