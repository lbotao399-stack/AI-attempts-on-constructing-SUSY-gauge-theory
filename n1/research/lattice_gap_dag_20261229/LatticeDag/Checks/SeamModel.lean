import LatticeDag.Seam
import LatticeDag.Checks.BoundsModel

/-!
# The leaf about the seam holds in the model

In the model of `BoundsModel` each field is the number `∫ f`, not 0. `SeamTranslation` holds there, for all labels and all numbers of periods. So the leaf is
consistent with the other leaves of `Bounds.lean`.
-/

open Filter GoT LatticeGap Function
noncomputable section
namespace LatticeDag.BoundsSplit.Model

theorem seam : SeamTranslation D := by
  refine Eventually.of_forall fun i 𝓥 S par δ q h _ => Eventually.of_forall fun N w hw _ _ => ?_
  show wordVal (zeroR _) zz i N _ = _ * wordVal (zeroR _) zz i N _
  rw [val_eq _ (fun _ _ => rfl), val_eq _ (fun _ _ => rfl), val, val, List.map_map, List.map_map, ← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  show ∫ x, shiftT _ s.1.2 x = _ * ∫ x, s.1.2 x
  rw [int_shift]
  by_cases p : par s.1.1 = 0
  · simp [seamSign, p]
  · have h0 : -∫ x, s.1.2 x = 0 := (h _ (hw s hs).1).2.2 p i N s.1.2
    rw [neg_eq_zero.1 h0, mul_zero]

end LatticeDag.BoundsSplit.Model
