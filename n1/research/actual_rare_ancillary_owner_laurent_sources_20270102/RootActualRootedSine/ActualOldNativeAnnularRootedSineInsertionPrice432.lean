import ActualOldNativePhysicalInputInsertion432
import ActualOldNativeAnnularSineInsertionPrice432
import ActualOldNativeSineZeroExtensionCore432
import ActualOldNativeRootedLinearGlobalBound432
import ActualOldNativeRootedLinearMapsRebound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}[NeZero N.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
-- Actual original finite rooted source applied to the sine change on the
-- same physical read roster. The local physical tangent is zero outside it.
theorem actualOldNativeAnnularRootedSineInsertionPrice432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:Config N.val)(E:Finset (Link N.val))(w:ActualFrameInput N.val)(c:Fin 3)
    (δ W:ℝ)(hδ:0≤δ)(hW:0≤W)(hW1:W≤1)
    (hU:∀f∈E,chord (U f)≤δ)(hw:∀f,‖fun k:Fin 3=>w (f,k)‖≤W)
    (hz:∀f,f∉E→w (f,c)=0)
    (K:ℕ)(hLK:L≤K)
    (hPL:∀x y o,((actualOrderedFrameTable D.rootL D.lift D.σL).pair x y o).length≤K)
    (hPR:∀x y o,((actualOrderedFrameTable D.rootR D.lift D.σR).pair x y o).length≤K):
    |actualFirstRecordRootedBondLinear432 D
        (fun f=>actualOldSineZeroNative432 (actualOldPhysicalInsertedField432 U w) E f c)-
      actualFirstRecordRootedBondLinear432 D (fun f=>actualOldSineZeroNative432 U E f c)-
      actualFirstRecordRootedBondLinear432 D (fun f=>w (f,c))|≤
      5*(K:ℝ)*(W^2+2*W*δ):=by
  let A:=fun f:Link N.val=>actualOldSineZeroNative432 (actualOldPhysicalInsertedField432 U w) E f c
        -actualOldSineZeroNative432 U E f c-w (f,c)
  have hA:∀f,|A f|≤W^2+2*W*δ:=by
    intro f
    by_cases hf:f∈E
    · change |actualOldSineZeroNative432 (actualOldPhysicalInsertedField432 U w) E f c-
          actualOldSineZeroNative432 U E f c-w (f,c)|≤_
      simp only [actualOldSineZeroNative432,hf,if_true,actualOldPhysicalInsertedField432]
      have h:=actualOldNativeAnnularSineInsertionPrice432 (U f) (fun k=>w (f,k))
        ((hw f).trans hW1) δ hδ (hU f hf) c
      let a:=‖fun k:Fin 3=>w (f,k)‖
      have ha:0≤a:=norm_nonneg _
      have haW:a≤W:=hw f
      have hmul:0≤(W-a)*(W+a):=mul_nonneg (sub_nonneg.mpr haW) (add_nonneg hW ha)
      have hmul2:0≤(W-a)*δ:=mul_nonneg (sub_nonneg.mpr haW) hδ
      exact h.trans (by change a^2+2*a*δ≤W^2+2*W*δ; nlinarith only [hmul,hmul2])
    · simp [A,actualOldSineZeroNative432,hf,hz f hf]
      positivity
  have h:=actualOldNativeRootedRecordGlobalBound432 hL D A (W^2+2*W*δ)
    (by positivity) hA K hLK hPL hPR
  rw [←actualOldRecordRootedLinearMapApply432] at h
  have hAeq:A=(fun f=>actualOldSineZeroNative432 (actualOldPhysicalInsertedField432 U w) E f c)-
      (fun f=>actualOldSineZeroNative432 U E f c)-(fun f=>w (f,c)):=rfl
  rw [hAeq,map_sub,map_sub] at h
  simpa only [actualOldRecordRootedLinearMapApply432] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRootedSineInsertionPrice432
