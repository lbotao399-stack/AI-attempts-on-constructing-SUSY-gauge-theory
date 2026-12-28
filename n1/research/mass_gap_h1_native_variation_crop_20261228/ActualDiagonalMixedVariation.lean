import XuGap.ActualDiagonalProjected
import XuGap.ActualNativeQuadratic
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
variable (A:ActualDiagonalOp S e)
variable (F D:ℕ→Module.End ℂ S.resolution.smooth)
  (hF:OriginalRowModel S e hp F) (hD:OriginalRowModel S e hp D)
abbrev actualRowBlocks (G:ℕ→Module.End ℂ S.resolution.smooth) (hG:OriginalRowModel S e hp G):=
  actualOriginalNativeBlocks S e (fun n=>(hp n).le) G hG.bounds.1 hG.bounds.2
abbrev actualRowRapid (G:ℕ→Module.End ℂ S.resolution.smooth) (hG:OriginalRowModel S e hp G):=
  nativeActualRapidMapFromWindows U S e (fun n=>(hp n).le) (actualRowBlocks S e hp G hG) hp hG.degree hG.rows

theorem actualDiagonal_mixed_original_block (z:ℂ)
    (h:∀ i,A.F i*F i+z • (F i*A.F i)=D i) (l m i:ℕ):
    (A.block hp l).data i*(actualRowBlocks S e hp F hF).data l m i+
      z • ((actualRowBlocks S e hp F hF).data l m i*(A.block hp m).data i)=
      (actualRowBlocks S e hp D hD).data l m i:=by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    actualRowBlocks,actualOriginalNativeBlocks_apply,ActualDiagonalOp.block_apply]
  have h1:originalSmoothCut S (e i*l) (S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v)))=
      originalSmoothCut S (e i*l) (F i (originalSmoothCut S (e i*m) v)):=by
    apply Subtype.ext
    change S.cut (e i*l) (S.cut (e i*l) (F i (originalSmoothCut S (e i*m) v)))=_
    rw [←ContinuousLinearMap.mul_apply,S.nested le_rfl]
    rfl
  have h2:originalSmoothCut S (e i*m) (A.F i (originalSmoothCut S (e i*m) v))=
      A.F i (originalSmoothCut S (e i*m) v):=Subtype.ext
        (actualDiagonal_preserve_original S e A.F A.cut m i v)
  rw [h1,h2,←A.cut i l (by positivity)]
  have h':=congrArg (fun M:Module.End ℂ S.resolution.smooth=>S.cut (e i*l) (M (originalSmoothCut S (e i*m) v):H)) (h i)
  simpa only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,Submodule.coe_add,Submodule.coe_smul,map_add,map_smul] using h'

theorem actualDiagonal_mixed_aux (z:ℂ) (h:∀ i,A.F i*F i+z • (F i*A.F i)=D i)
    (m:ℕ) (x:(actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth)
    (hx:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le))):
    (A.rapid hp U).value _ ((actualRowRapid U S e hp F hF).linear _ x)+
      z • (actualRowRapid U S e hp F hF).value _ (A.native hp U x)=
       (actualRowRapid U S e hp D hD).value _ x:=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let B:=actualRowBlocks S e hp F hF
  let C:=actualRowBlocks S e hp D hD
  let RF:=actualRowRapid U S e hp F hF
  let RD:=actualRowRapid U S e hp D hD
  let y:=A.native hp U x
  have hy:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) y=(y:Hilbert U S e (fun n=>(hp n).le)):=
    actualDiagonal_core_preserve U S e hp A.F A.degree A.raw A.cut m x hx
  have hproj (l:ℕ):scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l)
      ((A.rapid hp U).value T.resolution (RF.linear T.resolution x)+z • RF.value T.resolution y)=
    scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l) (RD.value T.resolution x):=by
    rw [map_add,map_smul,actualDiagonal_projected U S e hp A l (RF.linear T.resolution x)]
    have hF1:=nativeActualRapidMap_aux_agreement U S e (fun n=>(hp n).le) B hp hF.degree hF.rows m x hx
    have hF2:=nativeActualRapidMap_aux_agreement U S e (fun n=>(hp n).le) B hp hF.degree hF.rows m y hy
    have hD1:=nativeActualRapidMap_aux_agreement U S e (fun n=>(hp n).le) C hp hD.degree hD.rows m x hx
    change nativeLimitBlock U S e _ (A.blocks hp) l l (RF.value T.resolution x)+
      z • scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l) (RF.value T.resolution y)=_
    -- diagonal left block already cuts in, first move true projection into RF
    have hright:=nativeLimitBlock_right U S e (fun n=>(hp n).le) (A.blocks hp) l (show l≤l from le_rfl)
    have hR (u:Hilbert U S e (fun n=>(hp n).le)):
        nativeLimitBlock U S e _ (A.blocks hp) l l u=
        nativeLimitBlock U S e _ (A.blocks hp) l l (scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l) u):=
      (DFunLike.congr_fun hright u).symm
    have hL (G:NativeCutBlocks S e) (u:Hilbert U S e (fun n=>(hp n).le)):
      scaledCut U S e (fun n=>(hp n).le) l (Nat.cast_nonneg l) ((nativeActualLimitBlocks U S e _ G).out m u)=nativeLimitBlock U S e _ G l m u:=
      DFunLike.congr_fun (nativeActualLimitBlocks_left U S e _ G l m) u
    rw [hR,show RF.value T.resolution x=_ from hF1,show RF.value T.resolution y=_ from hF2,
      show RD.value T.resolution x=_ from hD1,hL B,hL B,hL C]
    have hY:(y:Hilbert U S e (fun n=>(hp n).le))=(A.block hp m).limit U S e _ x:=
      actualDiagonal_core_exact U S e hp A.F A.degree A.raw A.cut m x hx
    rw [hY]
    -- both native bounded products are exact componentwise
    let a:=A.block hp l
    let b:=nativeBoundedBlock S e B l m
    let c:=A.block hp m
    let d:=nativeBoundedBlock S e C l m
    have hh:=actualNativeBounded_quadratic U S e hp a b b c d z 1
      (fun i=>by simpa [a,b,c,d,nativeBoundedBlock,B,C] using
        actualDiagonal_mixed_original_block S e hp A F D hF hD z h l m i)
    rw [one_smul] at hh
    exact DFunLike.congr_fun hh (x:Hilbert U S e (fun n=>(hp n).le))
  exact tendsto_nhds_unique ((scaledCut_exhaust U S e (fun n=>(hp n).le) _).congr' (Eventually.of_forall hproj))
    (scaledCut_exhaust U S e (fun n=>(hp n).le) _)

theorem actualDiagonal_mixed_native (z:ℂ)
    (h:∀ i,A.F i*F i+z • (F i*A.F i)=D i):
    A.native hp U*(actualRowRapid U S e hp F hF).linear _+
      z • ((actualRowRapid U S e hp F hF).linear _*A.native hp U)=
       (actualRowRapid U S e hp D hD).linear _:=by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  have hh:=actualRapidBandMap_quadratic_extension U S e hp T
    (A.rapid hp U) (actualRowRapid U S e hp F hF) (actualRowRapid U S e hp F hF)
    (A.rapid hp U) (actualRowRapid U S e hp D hD) z 1 (fun n x hx=>by
      have hcut:=actualAuxCut_right_sandwich U S e (fun n=>(hp n).le) T
        (actualJointSpectrum_continuous U S e _ hp) n 1 (Nat.cast_nonneg n) (by norm_num) hp
      have hfix:scaledCut U S e (fun n=>(hp n).le) (↑(n+1:ℕ)) (Nat.cast_nonneg (n+1)) x=(x:Hilbert U S e (fun n=>(hp n).le)):=by
        calc
          _ = scaledCut U S e _ (↑(n+1:ℕ)) (Nat.cast_nonneg (n+1)) (T.cut n x):=by rw [hx]
          _ = _ := by simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
            (DFunLike.congr_fun hcut (x:Hilbert U S e (fun n=>(hp n).le))).trans hx
      rw [one_smul]
      exact actualDiagonal_mixed_aux U S e hp A F D hF hD z h (n+1) x hfix)
  simpa using hh

#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_mixed_native
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_mixed_original_block
#print axioms XuGap.ActualUltraPreHilbert.actualDiagonal_mixed_aux
end ActualUltraPreHilbert
end XuGap
