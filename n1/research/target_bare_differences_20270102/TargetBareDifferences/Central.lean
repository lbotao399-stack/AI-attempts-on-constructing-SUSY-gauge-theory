import TargetBareDifferences.Seams
import TargetBareDifferences.Difference
import TargetProductBridge.BareDerivative

/-! An element of the original centred-difference structure. Its lattice law holds everywhere. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open TargetProductBridge
variable {N : ℕ+}

def observe (x : Paper.Lattice N) : Bare →ₗ[ℂ] OneSite.Obs N where
  toFun v := fun U => bareField x U v
  map_add' u v := by
    funext U
    exact map_add (seenGluinos x) (u.val (seenLinks x U)) (v.val (seenLinks x U))
  map_smul' r v := by
    funext U
    exact map_smul (seenGluinos x) r (v.val (seenLinks x U))

theorem forward (x : Paper.Lattice N) (i : Fin 4) (v : Bare) :
    observe x (slide (unit i) v) = OneSite.shift N i (observe x v) :=
  funext fun U => unit_field i x U v

theorem backward (x : Paper.Lattice N) (i : Fin 4) (v : Bare) :
    observe x (slide (-unit i) v) = shiftInv N i (observe x v) := by
  apply shift_injective N i
  rw [← forward, slide_cancel, shift_shiftInv]

theorem on_sites (x : Paper.Lattice N) (r : ℝ) (F : End) (i : Fin 4) (v : Bare) :
    observe x (field r F (derivative i v)) =
      (r : ℂ) • (OneSite.shift N i (observe x (field r F v)) -
        shiftInv N i (observe x (field r F v))) := by
  rw [field_derivative]
  change observe x ((r : ℂ) • (slide (unit i) _ - slide (-unit i) _)) = _
  rw [map_smul, map_sub, forward, backward]

def mix (p : ℕ → ℝ) (sizes : ℕ → ℕ → ℕ+) (F : ℕ → ℕ → End) (m n : ℕ) : End :=
  field (sizes m n / (2 * p m) : ℝ) (F m n)

def central (p : ℕ → ℝ) (sizes : ℕ → ℕ → ℕ+) (F : ℕ → ℕ → End) :
    BareCentralDiff p sizes (mix p sizes F) where
  D := derivative
  lat := fun i v => Filter.Eventually.of_forall fun m => Filter.Eventually.of_forall fun n U =>
    congrFun (on_sites (N := sizes m n) 0 (sizes m n / (2 * p m) : ℝ) (F m n) i v) U

end
end TargetBareDifferences

#print axioms TargetBareDifferences.observe
#print axioms TargetBareDifferences.forward
#print axioms TargetBareDifferences.backward
#print axioms TargetBareDifferences.on_sites
#print axioms TargetBareDifferences.mix
#print axioms TargetBareDifferences.central
