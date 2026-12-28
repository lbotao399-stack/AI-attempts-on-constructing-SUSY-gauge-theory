import XuGap.ActualPhysicalShellRotate
import XuGap.ActualRotateTransferPatch
import XuGap.ActualEvenBoostPowers67
noncomputable section
open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
def ActualLongitudinalWeight (i:ι) (j:ℝ):Prop:=
  ∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,(X.fields.form i).read x u v=(↑(τ^j):ℂ)*(X.fields.form i).read
        (X.action.position a x) (X.action.transform a u) (X.action.transform a v)
def ActualRotationRead (i k:ι) (a:L):Prop:=
  ∀ x u v,(X.fields.form i).read x u v=(X.fields.form k).read
    (X.action.position a x) (X.action.transform a u) (X.action.transform a v)
def ActualRotatedOddWeight (i:ι) (j:ℝ) (z:ℂ):Prop:=
  ∃ (a:L) (k:ι),X.action.momentum a=spatialTurn (actualNullRotation z)∧
    ActualRotationRead X i k a∧ X.fields.parity k=true∧ActualLongitudinalWeight X k j
def ActualRotatedEvenWeight (K:ActualOperators8Labels X.fields) (i:ι) (j:ℝ) (z:ℂ):Prop:=
  ∃ (a:L) (k:ι),X.action.momentum a=spatialTurn (actualNullRotation z)∧
    ActualRotationRead X i k a∧ X.fields.parity k=false∧
    ActualLongitudinalWeight X (K.qLabel 0 k) (j+1/2)∧
    ActualLongitudinalWeight X (K.barLabel 0 k) (j+1/2)
variable (K:ActualOperators8Labels X.fields) (i:ι) (j:ℝ) (z:ℂ)
include K in
theorem actualAllAxisOdd_refined5 (h:ActualRotatedOddWeight X i j z) {R:ℝ} (hR:0<R) (χ:CompactTransfer)
    (hSupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→
      ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
        C*(E*s)^(j+1):=by
  obtain ⟨a,k,ha,hRot,hp,hW⟩:=h
  let R₀:=actualSpatialAxes (actualNullRotation z)
  let f:=actualRotateCompact R₀ χ
  obtain ⟨C,hC,hb⟩:=actualOddBoost_refined5 X K k hp j hW hR f.test (fun x hx=>actualRotateCompact_radius R₀ χ hSupp x hx)
  refine ⟨C+1,by positivity,fun s L₀ hs hL=>?_⟩
  filter_upwards [self_mem_nhdsWithin,hb s L₀ hs hL 1 zero_lt_one] with E hE h
  have he:0<E:=hE
  have h':=actualRotation_shell X a (actualNullRotation z) ha hRot (mul_nonneg he.le hL.le) (E*s) χ.test
  rw [←actualRotateCompact_test] at h'
  exact h'.trans h
include K in
theorem actualAllAxisOdd_coarse7 (h:ActualRotatedOddWeight X i j z) {R D:ℝ} (hR:0<R) (hD:0<D)
    (χ:CompactTransfer) (hSupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C:ℝ,0≤C∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
        C*(E*L₀)^(j+1)*(s/L₀)^((3:ℝ)/2):=by
  obtain ⟨a,k,ha,hRot,hp,hW⟩:=h
  let R₀:=actualSpatialAxes (actualNullRotation z)
  let f:=actualRotateCompact R₀ χ
  obtain ⟨C,hC,hb⟩:=actualOddBoost_coarse7 X K k hp j hW hR hD f.test (fun x hx=>actualRotateCompact_radius R₀ χ hSupp x hx)
  refine ⟨C,hC,fun E s L₀ hE hs hL he hsl=>?_⟩
  have h':=actualRotation_shell X a (actualNullRotation z) ha hRot (mul_nonneg hE.le hL.le) (E*s) χ.test
  rw [←actualRotateCompact_test] at h'
  exact h'.trans (hb E s L₀ hE hs hL he hsl)
theorem actualAllAxisEven_refined6 (h:ActualRotatedEvenWeight X K i j z) {R:ℝ} (hR:0<R) (χ:CompactTransfer)
    (hn:∀ p∈tsupport χ.f,⟪p,nullChart z⟫_ℝ≠0) (hSupp:∀ p,χ.test p≠0→‖p‖≤R):
    ∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→
      ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
        C*(E^(j+1)*√L₀*s^(j+1/2)):=by
  obtain ⟨a,k,ha,hRot,hp,hq,hb⟩:=h
  let R₀:=actualSpatialAxes (actualNullRotation z)
  let f:=actualRotateCompact R₀ χ
  obtain ⟨C,hC,hc⟩:=actualEvenBoost_refined6 X K k hp j hq hb hR f (actualRotateNull_patch z χ hn)
    (fun x hx=>actualRotateCompact_radius R₀ χ hSupp x hx)
  refine ⟨C+1,by positivity,fun s L₀ hs hL=>?_⟩
  filter_upwards [self_mem_nhdsWithin,hc s L₀ hs hL 1 zero_lt_one] with E hE h
  have he:0<E:=hE
  have h':=actualRotation_shell X a (actualNullRotation z) ha hRot (mul_nonneg he.le hL.le) (E*s) χ.test
  rw [←actualRotateCompact_test] at h'
  exact h'.trans (h.trans_eq (by ring))
theorem actualAllAxisEven_coarse7 (h:ActualRotatedEvenWeight X K i j z) {R D:ℝ} (hR:0<R) (hD:0<D)
    (χ:CompactTransfer) (hn:∀ p∈tsupport χ.f,⟪p,nullChart z⟫_ℝ≠0) (hSupp:∀ p,χ.test p≠0→‖p‖≤R):
    ∃ C:ℝ,0≤C∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form i) (E*L₀) 0) (E*L₀) 1)‖≤
        C*(E*L₀)^(j+1)*√(s/L₀):=by
  obtain ⟨a,k,ha,hRot,hp,hq,hb⟩:=h
  let R₀:=actualSpatialAxes (actualNullRotation z)
  let f:=actualRotateCompact R₀ χ
  obtain ⟨C,hC,hc⟩:=actualEvenBoost_coarse7 X K k hp j hq hb hR hD f (actualRotateNull_patch z χ hn)
    (fun x hx=>actualRotateCompact_radius R₀ χ hSupp x hx)
  refine ⟨C,hC,fun E s L₀ hE hs hL he hsl=>?_⟩
  have h':=actualRotation_shell X a (actualNullRotation z) ha hRot (mul_nonneg hE.le hL.le) (E*s) χ.test
  rw [←actualRotateCompact_test] at h'
  exact h'.trans (hc E s L₀ hE hs hL he hsl)
#print axioms XuGap.actualAllAxisOdd_refined5
#print axioms XuGap.actualAllAxisOdd_coarse7
#print axioms XuGap.actualAllAxisEven_refined6
#print axioms XuGap.actualAllAxisEven_coarse7
end XuGap
