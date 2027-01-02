import ActualOldNativeCompressionCorrectorPaths432
import ActualOldNativePathEnvelope432
import ActualOldNativeColorPathRowColPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix ENNReal
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m):=Classical.decEq _
private theorem commonEnvelopeLeaf432(w t q:ℝ)(z:ℂ)(hw:0≤w)(ht:0≤t)(hq:0≤q)(h:‖z‖≤t*q):
    ENNReal.ofReal (w*‖z‖)≤ENNReal.ofReal t*ENNReal.ofReal (w*‖(q:ℂ)‖):=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,←ENNReal.ofReal_mul ht,mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hw)
/-- Positive majorant on the actual original grouped residual roster.
The inserted canonical read and its weight are retained. E is the common
unmarked product majorant and D the one-marked product majorant. -/
def actualOldNativeGroupedResidualCommonEnvelope432
    (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(X:Config n)(readX:Link n→List Read)(a:ℝ)
    (E D:ActualOldNativePathEnvelope432 F.raw):
    ActualOldNativePathEnvelope432 (actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a) where
  value i j p c d:=D.value i j p c d+
    (canonicalRoute (F.raw.lift i j p)).length*(∑e:Fin 3,E.value i j p c e)
  nonneg i j p c d:=add_nonneg (D.nonneg _ _ _ _ _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _=>E.nonneg _ _ _ _ _)))

/-- Each actual label may have a different local common pure gauge. This
receiver sums only the common positive envelope, not row bounds evaluated
in different gauges. The one canonical compensation and repeated product
labels are unchanged. -/
theorem actualOldNativeGroupedResidualCommonEnvelopeRows432
    (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(X:Config n)(readX:Link n→List Read)(a t:ℝ)
    (E D:ActualOldNativePathEnvelope432 F.raw)(ht:0≤t)
    (h:∀i j p c d,‖(actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a).coeff i j p c d‖≤
      t*(actualOldNativeGroupedResidualCommonEnvelope432 F L hL hn X readX a E D).value i j p c d)
    (i:ActualOldNativeSpinCompression432 n m×Fin 3):
    actualOldNativeColorPathRowPrice432 (actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a) i≤
      ENNReal.ofReal t * actualOldNativeColorPathRowPrice432
        (actualOldNativeGroupedResidualCommonEnvelope432 F L hL hn X readX a E D).bank i:=by
  let G:=actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a
  let Q:=actualOldNativeGroupedResidualCommonEnvelope432 F L hL hn X readX a E D
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold actualOldNativeColorPathEntryPrice432
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  change ENNReal.ofReal (G.weight i.1 j.1 p*‖G.coeff i.1 j.1 p i.2 j.2‖)≤
    ENNReal.ofReal t*ENNReal.ofReal (G.weight i.1 j.1 p*‖((Q.value i.1 j.1 p i.2 j.2:ℝ):ℂ)‖)
  exact commonEnvelopeLeaf432 _ _ _ _ (G.weight_nonneg _ _ _) ht (Q.nonneg _ _ _ _ _) (h _ _ _ _ _)

theorem actualOldNativeGroupedResidualCommonEnvelopeCols432
    (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(X:Config n)(readX:Link n→List Read)(a t:ℝ)
    (E D:ActualOldNativePathEnvelope432 F.raw)(ht:0≤t)
    (h:∀i j p c d,‖(actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a).coeff i j p c d‖≤
      t*(actualOldNativeGroupedResidualCommonEnvelope432 F L hL hn X readX a E D).value i j p c d)
    (j:ActualOldNativeSpinCompression432 n m×Fin 3):
    actualOldNativeColorPathColPrice432 (actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a) j≤
      ENNReal.ofReal t * actualOldNativeColorPathColPrice432
        (actualOldNativeGroupedResidualCommonEnvelope432 F L hL hn X readX a E D).bank j:=by
  let G:=actualOldNativeCompressionGroupedResidual432 F L hL hn X readX a
  let Q:=actualOldNativeGroupedResidualCommonEnvelope432 F L hL hn X readX a E D
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  unfold actualOldNativeColorPathEntryPrice432
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  change ENNReal.ofReal (G.weight i.1 j.1 p*‖G.coeff i.1 j.1 p i.2 j.2‖)≤
    ENNReal.ofReal t*ENNReal.ofReal (G.weight i.1 j.1 p*‖((Q.value i.1 j.1 p i.2 j.2:ℝ):ℂ)‖)
  exact commonEnvelopeLeaf432 _ _ _ _ (G.weight_nonneg _ _ _) ht (Q.nonneg _ _ _ _ _) (h _ _ _ _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGroupedResidualCommonEnvelopeRows432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGroupedResidualCommonEnvelopeCols432
