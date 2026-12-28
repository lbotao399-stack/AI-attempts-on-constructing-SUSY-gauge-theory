import XuGap.ActualU2CoordinateSaturation
import XuGap.ActualU2PairPfExact
namespace XuGap.ActualU2AuxiliaryMatched
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2ComplementPf ActualU2CoordinateSaturation
open ActualU2PairPfStandard ActualU2PairPfExact
theorem paired_complement_word (k r:ℕ)
    (A:Matrix (Fin (Nslots k r)) (Fin (Nslots k r)) ℂ)
    (π:Equiv.Perm (Fin (Nslots k r))) (b:Fin r→ℂ)
    (h:tailMatrix (A.submatrix π π)=Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b)) :
    orderedWord (Nslots k r) k A (coordinateRows k r π)=((sign π:ℤ):ℂ)*(∏ j,b j) := by
  rw [actual_coordinate_saturated_word,h,standard_pf_exact]
#print axioms paired_complement_word
end
end XuGap.ActualU2AuxiliaryMatched
