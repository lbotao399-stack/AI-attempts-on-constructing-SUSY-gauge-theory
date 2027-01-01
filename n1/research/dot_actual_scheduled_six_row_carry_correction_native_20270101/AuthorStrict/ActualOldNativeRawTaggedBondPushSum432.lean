import ActualOldNativeRawTaggedPredictorCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem actualOldRawTaggedBondPushSum432(e:Link m) (f:TagB→ℝ):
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


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawTaggedBondPushSum432
