import XuGap.ActualDiagonalRawEq13
import XuGap.ActualFiniteBandUltralimitNativeTimeCore
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
variable (F:ℕ→Module.End ℂ S.resolution.smooth) (d:ℕ) (hRaw:ActualRawEq13 S e F d)
def actualDiagonalRow := actualOriginalRowModel_fromRawEq13 S e hp F d hRaw
def actualDiagonalBlocks := actualOriginalNativeBlocks S e (fun n=>(hp n).le) F
  (actualDiagonalRow S e hp F d hRaw).bounds.1 (actualDiagonalRow S e hp F d hRaw).bounds.2
def actualDiagonalRapid := nativeActualRapidMapFromWindows U S e (fun n=>(hp n).le)
  (actualDiagonalBlocks S e hp F d hRaw) hp d (actualDiagonalRow S e hp F d hRaw).rows

variable (hCut:∀ n (E:ℝ),0≤E→∀ x:S.resolution.smooth,
    S.cut (e n*E) (F n x)=(F n (originalSmoothCut S (e n*E) x):H))
include hCut in
theorem actualDiagonal_preserve_original (m i:ℕ) (x:H) :
    S.cut (e i*m) (F i (originalSmoothCut S (e i*m) x))=
      (F i (originalSmoothCut S (e i*m) x):H) := by
  rw [hCut i m (by positivity)]
  congr 2
  apply Subtype.ext
  change S.cut (e i*m) (S.cut (e i*m) x)=S.cut (e i*m) x
  rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl]

include hCut in
theorem actualDiagonal_blocks_stable (m l i:ℕ) (hl:m≤l) :
    (actualDiagonalBlocks S e hp F d hRaw).data l m i=
      (actualDiagonalBlocks S e hp F d hRaw).data m m i := by
  apply ContinuousLinearMap.ext
  intro v
  unfold actualDiagonalBlocks
  simp only [actualOriginalNativeBlocks_apply]
  have hm:=actualDiagonal_preserve_original S e F hCut m i v
  calc
    _ = S.cut (e i*l) (S.cut (e i*m) (F i (originalSmoothCut S (e i*m) v))) := by rw [hm]
    _ = _ := by rw [←ContinuousLinearMap.mul_apply,S.nested_reverse_actual (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (hp i).le)]

include hCut in
theorem actualDiagonal_limitBlock_stable (m l:ℕ) (hl:m≤l) :
    nativeLimitBlock U S e (fun n=>(hp n).le) (actualDiagonalBlocks S e hp F d hRaw) l m=
      nativeLimitBlock U S e (fun n=>(hp n).le) (actualDiagonalBlocks S e hp F d hRaw) m m := by
  apply hilbert_ext_embed
  intro x
  unfold nativeLimitBlock
  simp only [mapHilbert_embed]
  congr 1
  apply (equiv U S e (fun n=>(hp n).le)).injective
  apply Subtype.ext
  funext i
  change (actualDiagonalBlocks S e hp F d hRaw).data l m i (x.seq.val i)=
    (actualDiagonalBlocks S e hp F d hRaw).data m m i (x.seq.val i)
  rw [actualDiagonal_blocks_stable S e hp F d hRaw hCut m l i hl]

include hCut in
theorem actualDiagonal_out (m:ℕ) :
    (nativeActualLimitBlocks U S e (fun n=>(hp n).le) (actualDiagonalBlocks S e hp F d hRaw)).out m=
      nativeLimitBlock U S e (fun n=>(hp n).le) (actualDiagonalBlocks S e hp F d hRaw) m m := by
  apply tendsto_nhds_unique ((nativeActualLimitBlocks U S e (fun n=>(hp n).le)
    (actualDiagonalBlocks S e hp F d hRaw)).out_tendsto m)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with l hl
  exact (actualDiagonal_limitBlock_stable U S e hp F d hRaw hCut m l hl).symm

include hCut in
theorem actualDiagonal_core_exact (m:ℕ)
    (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))) :
    (actualDiagonalRapid U S e hp F d hRaw).value _ x=
      nativeLimitBlock U S e (fun n=>(hp n).le) (actualDiagonalBlocks S e hp F d hRaw) m m x := by
  unfold actualDiagonalRapid
  rw [nativeActualRapidMap_aux_agreement U S e (fun n=>(hp n).le) _ hp d _ m x hx]
  rw [actualDiagonal_out U S e hp F d hRaw hCut]

#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_preserve_original
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_blocks_stable
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_limitBlock_stable
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_out
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_core_exact
end ActualUltraPreHilbert
end XuGap
