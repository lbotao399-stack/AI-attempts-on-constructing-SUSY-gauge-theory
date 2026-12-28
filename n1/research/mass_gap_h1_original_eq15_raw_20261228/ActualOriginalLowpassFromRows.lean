import XuGap.ActualOriginalVariationFromEq13
import XuGap.ActualOriginalSpinCovariance
import XuGap.ActualOriginalCenteredLowpass
import XuGap.ActualUncutVariationShift
noncomputable section
open Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L ι : Type*} [Group L] [TopologicalSpace L]
variable (T : JointSpectrum H) (X : ContinuumSector T L ι)
variable (e : ℕ→ℝ) (hp : ∀ i,0<e i) (m : ℕ) (hm : 0<m)
variable (F G : ℕ→Module.End ℂ T.resolution.smooth)
variable (hFG : ∀ i (u v:T.resolution.smooth),⟪(F i u:H),(v:H)⟫_ℂ=⟪(u:H),(G i v:H)⟫_ℂ)
variable (HF : OriginalRowModel T e hp F) (HG : OriginalRowModel T e hp G)
variable (c : ℕ→ℝ)
def actualOriginalCenterEnd (i : ℕ) := F i*G i-(↑(c i):ℂ) • 1

include hFG HF HG in
theorem actualOriginalCenteredCut_exists :
    ∃ Y:ℕ→H→L[ℂ] H, ∀ i v,Y i v=T.cut (e i*m)
      (actualOriginalCenterEnd T F G c i (X.energy.core (mul_nonneg (hp i).le (Nat.cast_nonneg m)) v)) := by
  obtain ⟨C,hC,hB⟩ := actualOriginalProduct_column_fromEq13 T e hp F G G hFG
    HF.bounds HG.bounds HF.degree HG.degree HF.rows HG.rows m
  have hBound (i:ℕ) (v:H) : ‖originalUncutColumn T e (actualOriginalCenterEnd T F G c) m i v‖≤(C+|c i|)*‖v‖ := by
    change ‖(F i (G i (originalSmoothCut T (e i*m) v)):H)-
      (↑(c i):ℂ) • T.cut (e i*m) v‖≤_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,add_mul]
    exact add_le_add (hB i v) (mul_le_mul_of_nonneg_left ((T.cut_band (e i*m)).apply v) (abs_nonneg _))
  let Y i := T.cut (e i*m) * ((originalUncutColumn T e (actualOriginalCenterEnd T F G c) m i).mkContinuous (C+|c i|) (hBound i))
  refine ⟨Y,fun i v=>?_⟩
  change T.cut (e i*m) (actualOriginalCenterEnd T F G c i (originalSmoothCut T (e i*m) v))=_
  have hEq : originalSmoothCut T (e i*m) v=X.energy.core (mul_nonneg (hp i).le (Nat.cast_nonneg m)) v := Subtype.ext rfl
  rw [hEq]

variable (Y : ℕ→H→L[ℂ] H)
variable (hY : ∀ i v,Y i v=T.cut (e i*m)
      (actualOriginalCenterEnd T F G c i (X.energy.core (mul_nonneg (hp i).le (Nat.cast_nonneg m)) v)))
variable (par : Bool)
variable (HFV : ∀ z:ℂ, OriginalRowModel T e hp (actualOriginalScaledVariation T (fun i=>(e i)⁻¹) (X.fields.susy.spin z) par F))
variable (HGV : ∀ z:ℂ, OriginalRowModel T e hp (actualOriginalScaledVariation T (fun i=>(e i)⁻¹) (X.fields.susy.spin z) par G))

include hm hY hFG HF HG par HFV HGV in
theorem actualOriginalLowpass_fromEq13 (R : ℝ)
    (hLoc : ∀ i z x (y w:Spatial),R<‖w-y‖ →
      Commute (oddDiff (X.fields.susy.spin z) (T.shiftCore ((e i)⁻¹ • (x+spaceVector y)) (actualOriginalCenterEnd T F G c i)))
        (T.shiftCore ((e i)⁻¹ • (x+spaceVector w)) (actualOriginalCenterEnd T F G c i)) ∧
      Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (T.shiftCore ((e i)⁻¹ • (x+spaceVector y)) (actualOriginalCenterEnd T F G c i)))
        (T.shiftCore ((e i)⁻¹ • (x+spaceVector w)) (actualOriginalCenterEnd T F G c i)))
    (hScalar : ∀ i (f:𝓢(Momentum,ℂ)) (τ:ℝ),0<τ→∀ u v:T.resolution.smooth,
      ExcludesConstant (spaceSmear f (fun x=>⟪(u:H),(T.shiftCore x (actualOriginalCenterEnd T F G c i) v:H)⟫_ℂ) τ)) :
    ∃ C:ℝ,0≤C ∧ ∀ i {τ:ℝ},0<τ→∀ g:𝓢(Momentum,ℂ),(∀ k,g k≠0→‖k‖≤4) →
      ‖shellRead g τ (T.moving (Y i) (e i*m) (e i)⁻¹)‖≤shellCost g*(C*√τ) := by
  let Q := X.fields.susy
  have he (i:ℕ) : 0<e i*(m:ℝ) := mul_pos (hp i) (by exact_mod_cast hm)
  have hr (i:ℕ) : 0<(e i)⁻¹ := inv_pos.mpr (hp i)
  have hB (z:ℂ) := actualOriginalVariation_column_fromEq13 T e hp (fun i=>(e i)⁻¹)
    (Q.spin z) (Q.spin_hermitian z) par F G hFG HF HG (HFV z) (HGV z) c m
  choose K hK hBound using hB
  have hOrig (i:ℕ) (z:ℂ) (v:H) :
      ‖((↑(√((e i)⁻¹)):ℂ) • oddDiff (Q.spin z) (actualOriginalCenterEnd T F G c i)
        (X.energy.core (he i).le v):T.resolution.smooth)‖≤K z*‖v‖ := by
    have hEq : originalSmoothCut T (e i*m) v=X.energy.core (he i).le v := Subtype.ext rfl
    have h := hBound z i v
    change ‖(((↑(√((e i)⁻¹)):ℂ) • oddDiff (Q.spin z) (actualOriginalCenterEnd T F G c i))
      (originalSmoothCut T (e i*m) v):T.resolution.smooth)‖≤_
      at h
    rwa [hEq] at h
  apply actualOriginal_centeredLowpass T Q X.energy (fun i=>e i*m) (fun i=>(e i)⁻¹)
    he hr (actualOriginalCenterEnd T F G c) Y hY (m:ℝ) R (by exact_mod_cast hm)
    (fun i=>by rw [←mul_assoc,inv_mul_cancel₀ (hp i).ne',one_mul]) K hK
    (fun i z=>X.spin_rep (he i) z) ?_ hLoc ?_ ?_ hScalar
  · intro i x y
    exact actualShiftCore_symmetric T _ (actualCenteredSquare_symmetric (F i) (G i) (hFG i) (c i)) _
  · intro i z x y v
    exact actualUncutVariation_bound T Q X.energy (he i) _ z
      (fun y v=>actualOriginal_spin_covariance X y z v) (hK z) (hOrig i z) _ v
  · intro i z x v
    exact (actualUncutVariation_cont T Q X.energy (he i) _ z
      (fun y v=>actualOriginal_spin_covariance X y z v) (hOrig i z) v).comp
      (continuous_const.smul (continuous_const.add spaceVector.continuous))

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalCenteredCut_exists
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalLowpass_fromEq13
end ActualUltraPreHilbert
end XuGap