import XuGap.ActualUniformSeminorm
import XuGap.ActualCoreCompressionNoConstant
import XuGap.ActualMovingBoxWard
import XuGap.ActualOriginalSpinSeminorm
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L α:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {E:ℝ} (he:0<E)
 (D:α→Module.End ℂ S.resolution.smooth)
 (hD:ActualUniformSeminormRegular S D)
include hD in
theorem actualUniformWard_bound (z:ℂ):
    ∃ K:ℝ,0≤K∧∀ (d:α) (x:Momentum) (v:H),
      ‖oddDiff (X.fields.susy.spin z) (S.shiftCore x (D d)) (X.energy.core he.le v)‖≤K*‖v‖:=by
  let Q:=X.fields.susy.spin z
  have hQ:ActualUniformSeminormRegular S (fun _:α×Momentum=>Q):=
    ActualUniformSeminormRegular.constant S Q (actualOriginalSpin_semiregular X z)
  have hd:ActualUniformSeminormRegular S (fun dx:α×Momentum=>D dx.1):=by
    intro m
    obtain ⟨n,C,hC,h⟩:=hD m
    exact ⟨n,C,hC,fun dx=>h dx.1⟩
  have hs:=ActualUniformSeminormRegular.shift S hd (fun dx=>dx.2)
  have hV:ActualUniformSeminormRegular S (fun dx:α×Momentum=>oddDiff Q (S.shiftCore dx.2 (D dx.1))):=
    ActualUniformSeminormRegular.sub S (ActualUniformSeminormRegular.mul S hQ hs) (ActualUniformSeminormRegular.mul S hs hQ)
  obtain ⟨m,C,hC,h⟩:=ActualUniformSeminormRegular.norm S hV
  obtain ⟨n,hn⟩:=exists_nat_gt (max E 0)
  have hn':0<n:=by exact_mod_cast (le_max_right E 0).trans_lt hn
  have hE:E≤n:=(le_max_left E 0).trans hn.le
  refine ⟨C*(1+(n:ℝ))^m,by positivity,fun d x v=>?_⟩
  exact (h (d,x) (X.energy.core he.le v)).trans
    ((mul_le_mul_of_nonneg_left (actualSmoothCut_seminorm S hn' hE m v) hC).trans_eq (by ring))

include hD in
theorem actualUniformWard_cont (z:ℂ) (d:α) (x:Momentum) (v:H):
    Continuous (fun y:Spatial=>(oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) (D d)) (X.energy.core he.le v):H)):=by
  let Q:=X.fields.susy.spin z
  have hQ:=actualOriginalSpin_semiregular X z
  have hd:=ActualUniformSeminormRegular.each S hD d
  have hV:ActualSeminormRegular S (oddDiff Q (D d)):=by
    unfold oddDiff
    have h:=ActualSeminormRegular.add S (ActualSeminormRegular.mul S hQ hd)
      (ActualSeminormRegular.smul S (ActualSeminormRegular.mul S hd hQ) (-1:ℂ))
    convert h using 1
    rw [sub_eq_add_neg]
    exact congrArg (fun F:Module.End ℂ S.resolution.smooth=>Q*D d+F) (neg_one_smul ℂ (D d*Q)).symm
  have hShift (y:Spatial):
      oddDiff Q (S.shiftCore (x+spaceVector y) (D d))=
        S.shiftCore (x+spaceVector y) (oddDiff Q (D d)):=by
    have hQ':∀ y v,Q (S.translate y v)=S.translate y (Q v):=fun y v=>X.shift_spin y z v
    apply LinearMap.ext
    intro a
    exact S.shift_diff (x+spaceVector y) hQ' a
  change Continuous (fun y:Spatial=>(oddDiff Q (S.shiftCore (x+spaceVector y) (D d)) (X.energy.core he.le v):H))
  rw [show (fun y:Spatial=>(oddDiff Q (S.shiftCore (x+spaceVector y) (D d)) (X.energy.core he.le v):H))=
    (fun y:Spatial=>(S.shiftCore (x+spaceVector y) (oddDiff Q (D d)) (X.energy.core he.le v):H)) from
      funext fun y=>by rw [hShift]]
  exact (ActualSeminormRegular.shift_cont S hV (X.energy.core he.le v)).comp
    (continuous_const.add spaceVector.continuous)

include hD in
theorem actualUniformWard_box (R:ℝ)
    (hSym:∀ d, (D d).IsSymmetric)
    (hLoc:∀ d z (x:Momentum) (y w:Spatial),R<‖w-y‖→
      Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) (D d)))
        (S.shiftCore (x+spaceVector w) (D d))∧
      Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore (x+spaceVector y) (D d)))
        (S.shiftCore (x+spaceVector w) (D d))) :
    ∃ K:ℂ→ℝ,(∀ z,0≤K z)∧∀ d (Y:H→L[ℂ] H),
      (∀ v:H,Y v=S.cut E (D d (X.energy.core he.le v)))→
      ∀ z (w:Fin 3→ℝ),(∀ i,0<w i)→∀ x:Momentum,
        ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
          (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
          (S.moving Y E 1 (x+spaceVector y))‖≤K z*√(w 0*w 1*w 2):=by
  choose K hK hBound using fun z=>actualUniformWard_bound X he D hD z
  refine ⟨fun z=>oddConstant R (K z) (K z) spatialKernel,fun _=>sqrt_nonneg _,fun d Y hY z w hw x=>?_⟩
  have hSym' (y:Spatial):(S.shiftCore (x+spaceVector y) (D d)).IsSymmetric:=by
    intro u v
    exact actualShiftCore_formal S (D d) (D d) (hSym d) _ u v
  exact actualMovingBox_ofUncutWard S X.fields.susy X.energy he (by norm_num:0<(1:ℝ)) (D d) Y hY z (hK z) x
    (fun y=>by simpa using hSym' y)
    (fun y v hy=>by simpa using hLoc d z x y v hy)
    (fun y v=>by simpa using hBound z d (x+spaceVector y) v)
    (fun v=>by simpa using actualUniformWard_cont X he D hD z d x v) hw
#print axioms XuGap.actualUniformWard_bound
#print axioms XuGap.actualUniformWard_cont
#print axioms XuGap.actualUniformWard_box
end XuGap
