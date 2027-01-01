import ActualPaperCutoffOriginalComponents432
import ActualPaperSmoothRadiusCutoffLight432
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {n:Side}
def actualPaperNativeFaceCutoff432(r:ℝ)(U:Config SU.group n)(p:Cell n):ℝ:=
  actualPaperSmoothRadiusCutoff432 r (actualPortSU2MatrixEquiv432 (faceValue U p))
def actualPaperNativeCutoffComponent432(r:ℝ)(q:Support n)(U:Config SU.group n):ℝ:=
  ∏p:Cell n,if touched p⊆q then actualPaperNativeFaceCutoff432 r U p else 1
/-- The actual fixed smooth c_r multiplies only original bad components;
the hard UV threshold is small against the fixed cutoff radius. -/
theorem actualPaperNativeCutoffOriginalComponents432(b:BudgetPoint)(hB:1≤b.B)
    (r:ℝ)(hr:0<r)(ht:b.threshold^2≤r^2/2)(U:Config SU.group n):
    (∏p:Cell n,actualPaperNativeFaceCutoff432 r U p)=
      ∏q∈parts b (flags b.threshold U),actualPaperNativeCutoffComponent432 r q U:=by
  unfold actualPaperNativeCutoffComponent432
  apply actualPaperCutoffOriginalComponents432 b hB U
  intro p hp
  apply actualPaperSmoothRadiusNativeFlat432 hr
  exact (pow_le_pow_left₀ (SU.group.chord_nonneg _) hp 2).trans ht
/-- Each original scalar component is a genuine local function of raw U,
including all its literal registered face positions. -/
theorem actualPaperNativeCutoffComponentLocal432(r:ℝ)(q:Support n):
    LocalOn q (actualPaperNativeCutoffComponent432 (n:=n) r q):=by
  intro U V h
  unfold actualPaperNativeCutoffComponent432
  apply Finset.prod_congr rfl
  intro p _
  split_ifs with hp
  · unfold actualPaperNativeFaceCutoff432
    have he:faceValue U p=faceValue V p:=face_local p U V (agrees_mono h hp)
    rw [he]
  · rfl
/-- Component correction factor is never an amplifying scalar. -/
theorem actualPaperNativeCutoffComponentRange432(r:ℝ)(q:Support n)(U:Config SU.group n):
    0≤actualPaperNativeCutoffComponent432 r q U∧actualPaperNativeCutoffComponent432 r q U≤1:=by
  unfold actualPaperNativeCutoffComponent432
  have h(p:Cell n):0≤(if touched p⊆q then actualPaperNativeFaceCutoff432 r U p else 1)∧
      (if touched p⊆q then actualPaperNativeFaceCutoff432 r U p else 1)≤1:=by
    split_ifs
    · exact actualPaperSmoothRadiusRange432 _ _
    · norm_num
  exact ⟨Finset.prod_nonneg fun p _=>(h p).1,Finset.prod_le_one (fun p _=>(h p).1) (fun p _=>(h p).2)⟩
end
end Paper
#print axioms Paper.actualPaperNativeCutoffOriginalComponents432
#print axioms Paper.actualPaperNativeCutoffComponentLocal432
#print axioms Paper.actualPaperNativeCutoffComponentRange432
