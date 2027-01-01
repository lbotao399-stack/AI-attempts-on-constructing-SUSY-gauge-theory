import ActualOldNativeRawTagWeightCore432
import OriginalActualPredictorTrueMean851

/-! Exact original raw weighted connector mean is the same
uniform J-fold draw mean after pushing the finite actual decoder.
Every decoder multiplicity retained. No numerical approximation. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators
noncomputable section
variable {D B:Type}[Fintype D][Fintype B]
theorem actualOldRawPushWeightMean432 (decode:D→B)(X:B→SU2):
    actualAvg X (actualOldBoxPushWeight432 decode)=
      ∑ d:D,actualOldUniformReference432 D d • qvec (X (decode d)):=by
  classical
  unfold actualAvg actualOldBoxPushWeight432
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [ite_smul,eq_comm]

theorem actualOldRawUniformOffsetWeight432 (L J:ℕ)(d:Fin J→Fin 4→Fin L):
    actualOldUniformReference432 (Fin J→Fin 4→Fin L) d=1/(L:ℝ)^(4*J):=by
  unfold actualOldUniformReference432
  simp [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.cast_pow, one_div]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawPushWeightMean432
#print axioms Step17Source.Occupied.Marked.actualOldRawUniformOffsetWeight432
