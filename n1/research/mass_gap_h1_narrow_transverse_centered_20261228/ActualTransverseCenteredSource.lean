import XuGap.ActualTransverseEvenCenter
import XuGap.ActualMovingBoxWard
import XuGap.CenterSum
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {E:ℝ} (he:0<E)
variable {D:Type*} [AddCommGroup D] [Module ℂ D] {EP:EnergyPieces D H}
  {T:VacuumTranslations H} {F:PointForm EP}
theorem actualTransverse_centered_fromOriginalCentered (K:ℂ→ℝ) (hK:∀ z,0≤K z):
    ∃ C:ℝ,0≤C ∧ ∀ (a b c d:ℝ) {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ∀ (Y:H→L[ℂ] H), CenteredBand T F (S.moving Y E 1)→
      (∀ z (w:Fin 3→ℝ),(∀ i,0<w i)→∀ x:Momentum,
        ‖∫ y,boxKernel spatialKernel w 0 y • bandAct
          (X.fields.susy.scaledRealCut z X.energy he (by norm_num:0<(1:ℝ))) false
          (S.moving Y E 1 (x+spaceVector y))‖≤K z*√(w 0*w 1*w 2))→
      ‖S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
        S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 0‖≤C*√δ:=by
  obtain ⟨C,hC,h⟩:=actualTransverse_centered X he K hK
  obtain ⟨R,hR,hRing⟩:=actualMoving_rings S X.fields.susy X.energy K hK E he
  refine ⟨C,hC,fun a b c d δ hd hab hcd Y hCenter hFull=>?_⟩
  obtain ⟨bgrid⟩:=band_grid he.le
  have bT:TransferBand E (S.moving Y E 1):=by simpa only [one_mul] using bgrid.transfer S Y he.le (by norm_num:0≤(1:ℝ))
  have hRing0 (τ:ℝ)(ht:0<τ)(_hle:τ≤E):
      ‖shellRead centerRing.test τ (S.moving Y E 1)‖≤(R*√E)*(τ/E)^((1:ℝ)/2):=by
    have h0:=hRing he (by norm_num:0<(1:ℝ)) (one_mul E) ht Y (by simpa only [one_mul] using bT)
      (actualSpinRep S X.fields.susy he X.generators) hFull
    refine h0.trans_eq ?_
    rw [←Real.sqrt_eq_rpow,Real.sqrt_div ht.le, mul_assoc, mul_comm (Real.sqrt E),
      div_mul_cancel₀ _ (Real.sqrt_pos.2 he).ne']
  exact h a b c d hd hab hcd Y ((hCenter.sum bT he (by norm_num) hRing0).1) hFull

theorem actualTransverse_centered_originalWard
    (B:Module.End ℂ S.resolution.smooth) (Y:H→L[ℂ] H)
    (hY:∀ v:H,Y v=S.cut E (B (X.energy.core he.le v)))
    (hCenter:CenteredBand T F (S.moving Y E 1))
    (R:ℝ) (K:ℂ→ℝ) (hK:∀ z,0≤K z)
    (hSym:∀ x:Momentum,∀ y:Spatial,(S.shiftCore (x+spaceVector y) B).IsSymmetric)
    (hLoc:∀ z x (y w:Spatial),R<‖w-y‖→
      Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) B))
        (S.shiftCore (x+spaceVector w) B) ∧
      Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore (x+spaceVector y) B))
        (S.shiftCore (x+spaceVector w) B))
    (hBound:∀ z x (y:Spatial) (v:H),‖oddDiff (X.fields.susy.spin z)
      (S.shiftCore (x+spaceVector y) B) (X.energy.core he.le v)‖≤K z*‖v‖)
    (hCont:∀ z x (v:H),Continuous (fun y:Spatial=>
      (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) B) (X.energy.core he.le v):H))):
    ∃ C:ℝ,0≤C ∧ ∀ a b c d {δ:ℝ},0<δ→b-a≤δ→d-c≤δ→
      ‖S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Y*
        S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 0‖≤C*√δ:=by
  let K' (z:ℂ):=oddConstant R (K z) (K z) spatialKernel
  obtain ⟨C,hC,h⟩:=actualTransverse_centered_fromOriginalCentered (T:=T) (F:=F) X he K'
    (fun z=>Real.sqrt_nonneg _)
  refine ⟨C,hC,fun a b c d δ hd hab hcd=>h a b c d hd hab hcd Y hCenter ?_⟩
  intro z w hw x
  exact actualMovingBox_ofUncutWard S X.fields.susy X.energy he (by norm_num:0<(1:ℝ))
    B Y hY z (hK z) x
    (fun y=>by simpa using hSym x y)
    (fun y v hy=>by simpa using hLoc z x y v hy)
    (fun y v=>by simpa using hBound z x y v)
    (fun v=>by simpa using hCont z x v) hw

#print axioms XuGap.actualTransverse_centered_originalWard
#print axioms XuGap.actualTransverse_centered_fromOriginalCentered
end XuGap
