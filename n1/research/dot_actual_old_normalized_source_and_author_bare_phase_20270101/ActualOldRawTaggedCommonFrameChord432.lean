import ActualOldReverseRawTaggedPredictor432
import ActualOldSelectedBondCommonFrameChord432

/-! Same literal current moving RawGeo numerical Q(U), not a
separately chosen duplicate frame or predictor. On the actual
protected branch use its own chosen minimum, fallback own tag;
the objective comparison is in any common endpoint frame.
Convert the pushforward mass back to the exact J-fold tuple
sum without changing the tag alphabet. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

theorem actualOldRawTaggedBondPushSum432(e:Link m)(f:TagB→ℝ):
    (∑b:TagB,rawBondWeight432 G e b*f b)=
      ∑d:Fin JN→Box,actualOldUniformReference432 (Fin JN→Box) d*f (G.decode e d):=by
  classical
  unfold rawBondWeight432 actualOldBoxPushWeight432
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single (G.decode e d)]
  · simp
  · intro b _ h; simp [Ne.symm h]
  · simp

theorem actualOldRawTaggedCommonFrameChord432
    (U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (hδ:0<G.δQ)(hδ1:G.δQ<1)(e:Link m)(l r:SU2):
    chord (actualOldCommonFrame432 l r (rawPredictor432 G U a b hδ1.le e))≤
      (2/G.δQ)*(∑d:Fin JN→Box,actualOldUniformReference432 (Fin JN→Box) d*
        chord (actualOldCommonFrame432 l r (rawConnector432 G U a e (G.decode e d)))):=by
  classical
  rw [←actualOldRawTaggedBondPushSum432]
  unfold rawPredictor432
  apply actualOldCommonFrameSelectedChord432 _ _ (rawBondWeightNonneg432 G e)
    (rawBondWeightUnit432 G e) G.δQ hδ hδ1 l r _
  intro h q
  have hok:rawBondOK432 G U a e:=(rawBondOKActualCost432 G U a e hδ1.le).2 h
  simp only [rawSelectedBond432,hok,dif_pos]
  exact (actualUniqueMean _ _ (rawBondWeightUnit432 G e)
    (rawBondOKNonzero432 G U a e hδ1.le hok) q).1

end Step17Source.Occupied.Marked
