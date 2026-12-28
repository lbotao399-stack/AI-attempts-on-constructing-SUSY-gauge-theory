import XuGap.ActualNativeMomentumRead
import XuGap.ActualDiagonalNativeCore
import XuGap.ActualSpectralPlateauField
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H}
  (X:ContinuumSector S L ι) (U:Ultrafilter ℕ) (e:ℕ→ℝ) (hp:∀ n,0<e n)
def actualNativePMap (j:Fin 4):=
  actualDiagonalRapid U S e hp (actualOriginalP X e j) 1 (actualOriginalP_rawEq13 X e hp j)

theorem actualNativePBlock_read (j:Fin 4) (m i:ℕ):
    (actualDiagonalBlocks S e hp (actualOriginalP X e j) 1 (actualOriginalP_rawEq13 X e hp j)).data m m i=
      S.read (auxSymbol (actualClippedMomentum j m) (e i))*S.cut (e i*m) := by
  apply ContinuousLinearMap.ext
  intro v
  unfold actualDiagonalBlocks
  rw [actualOriginalNativeBlocks_apply,actualDiagonal_preserve_original S e (actualOriginalP X e j)
    (actualOriginalP_cut X e j) m i v,actualOriginalP_cut_read X e hp j m i v,
    actualClipped_rescale_cut (S:=S) e hp j m i]
  rfl

theorem actualNativeP_aux (j:Fin 4) (m:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))) :
    (actualNativePMap X U e hp j).value _ x=
      (actualJointSpectrum U S e (fun n=>(hp n).le) hp).read (actualClippedMomentum j m) x:=by
  let B:=actualDiagonalBlocks S e hp (actualOriginalP X e j) 1 (actualOriginalP_rawEq13 X e hp j)
  have hB:nativeLimitBlock U S e (fun n=>(hp n).le) B m m=
    auxRead U S e (fun n=>(hp n).le) (actualClippedMomentum j m) (actualClippedMomentum_bounded j m) m
      (actualClippedMomentum_bound j m)*scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m):=by
    apply hilbert_ext_embed
    intro u
    unfold nativeLimitBlock auxRead scaledCut
    simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
    congr 1
    apply (equiv U S e (fun n=>(hp n).le)).injective
    apply Subtype.ext
    funext i
    change B.data m m i (u.seq.val i)=S.read (auxSymbol (actualClippedMomentum j m) (e i))
      (S.cut (e i*m) (u.seq.val i))
    rw [actualNativePBlock_read X e hp j m i,ContinuousLinearMap.mul_apply]
  unfold actualNativePMap
  rw [actualDiagonal_core_exact U S e hp (actualOriginalP X e j) 1 _
    (actualOriginalP_cut X e j) m x hx]
  change nativeLimitBlock U S e (fun n=>(hp n).le) B m m x=_
  rw [hB,ContinuousLinearMap.mul_apply,hx,actualClippedMomentum_native]

#print axioms XuGap.ActualUltraPreHilbert.actualNativePBlock_read
#print axioms XuGap.ActualUltraPreHilbert.actualNativeP_aux
end ActualUltraPreHilbert
end XuGap
