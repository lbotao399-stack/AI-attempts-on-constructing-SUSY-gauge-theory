import XuGap.ActualCoreMatrixExcludes
import XuGap.ActualMovingCore
import XuGap.ActualOriginalNativeBlocks
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
open ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H)
omit [CompleteSpace H] in
theorem actualSmoothCut_seminorm {E:ℝ} {n:ℕ} (hn:0<n) (hE:E≤n) (m:ℕ) (v:H):
    S.resolution.pieces.p m (originalSmoothCut S E v)≤(1+(n:ℝ))^m*‖v‖:=by
  have hc:S.cut n*S.cut E=S.cut E:=by
    unfold JointSpectrum.cut
    rw [←S.mul (energySymbol_bounded _) (energySymbol_bounded _)]
    congr 1
    funext p
    by_cases hp:p.1≤E
    · simp [energySymbol,hp,hp.trans hE]
    · simp [energySymbol,hp]
  have hh:originalSmoothCut S E v=(S.resolution.input n).includeBand (S.cut E v):=by
    apply Subtype.ext
    change S.cut E v=S.resolution.slice n (S.cut E v)
    rw [←S.intervals n hn,←ContinuousLinearMap.mul_apply,hc]
  rw [hh]
  exact ((S.resolution.input n).bound m (S.cut E v)).trans
    (mul_le_mul_of_nonneg_left ((S.cut E).le_of_opNorm_le (S.cut_band E).contraction v |>.trans_eq (one_mul _)) (by positivity))

omit [CompleteSpace H] in
theorem actualCoreCompression_exists (D:Module.End ℂ S.resolution.smooth)
    (hD:ActualSeminormRegular S D) (E:ℝ):
    ∃ Y:H→L[ℂ] H,∀ v:H,Y v=S.cut E (D (originalSmoothCut S E v):H):=by
  obtain ⟨n,hn⟩:=exists_nat_gt (max E 0)
  have hn':0<n:=by exact_mod_cast (le_max_right E 0).trans_lt hn
  have hE:E≤n:=(le_max_left E 0).trans hn.le
  obtain ⟨m,C,hC,hD⟩:=ActualSeminormRegular.shift_bound S hD
  let B:= (S.cut E).toLinearMap.comp (S.resolution.smooth.subtype.comp (D.comp (originalSmoothCut S E)))
  have hb (v:H):‖B v‖≤C*(1+(n:ℝ))^m*‖v‖:=by
    change ‖S.cut E (D (originalSmoothCut S E v):H)‖≤_
    refine ((S.cut E).le_of_opNorm_le (S.cut_band E).contraction _ |>.trans_eq (one_mul _)).trans ?_
    have h:=hD 0 (originalSmoothCut S E v)
    rw [actualPairShiftCore_zero] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (actualSmoothCut_seminorm S hn' hE m v) hC).trans_eq (by ring))
  exact ⟨B.mkContinuous (C*(1+(n:ℝ))^m) hb,fun _=>rfl⟩

variable {S} {ι L:Type*} [Group L] [TopologicalSpace L] (X:ContinuumSector S L ι)
 (D:Module.End ℂ S.resolution.smooth)
 (hLocal:∀ A∈X.fields.fields Set.univ,∀ x:Momentum,∀ᶠ n:ℕ in atTop,
    Commute (S.shiftCore (spaceRay n+x) D) A.act)
 (hD:ActualSeminormRegular S D)
 (h0:⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ=0)
 {E:ℝ} (he:0<E)
include hLocal hD h0 in
theorem actualCoreCompression_noConstant :
    ∃ Y:H→L[ℂ] H,(∀ v:H,Y v=S.cut E (D (X.energy.core he.le v)))∧
      ∀ (g:𝓢(Momentum,ℂ)) (τ:ℝ),0<τ→∀ u v:H,
      ExcludesConstant (fun x=>⟪u,shellRead g τ (fun y=>S.moving Y E 1 (x+y)) v⟫_ℂ):=by
  obtain ⟨Y,hY⟩:=actualCoreCompression_exists S D hD E
  have hY':∀ v:H,Y v=S.cut E (D (X.energy.core he.le v)):=fun v=>hY v
  refine ⟨Y,hY',fun g τ _ u v=>?_⟩
  have hmat (x:Momentum):⟪u,S.moving Y E 1 x v⟫_ℂ=
      actualCoreMatrix (S:=S) D (X.energy.core he.le u) (X.energy.core he.le v) x:=by
    unfold actualCoreMatrix
    rw [actualMoving_core S X.fields.susy X.energy he D Y hY']
    rw [one_smul,←(S.cut_band E).hermitian]
    rfl
  simp_rw [shellRead_element (S.moving_regular Y he.le 1),hmat]
  exact actualCoreMatrix_excludes X D hLocal hD h0 (inverseKernel g) τ
    (X.energy.core he.le u) (X.energy.core he.le v)

#print axioms XuGap.actualSmoothCut_seminorm
#print axioms XuGap.actualCoreCompression_exists
#print axioms XuGap.actualCoreCompression_noConstant
end XuGap
