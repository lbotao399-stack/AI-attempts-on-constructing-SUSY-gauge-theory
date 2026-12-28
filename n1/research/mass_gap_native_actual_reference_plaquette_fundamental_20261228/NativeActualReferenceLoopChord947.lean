import XuGap.NativeActualLiftedFramePath947
import XuGap.NativePhysicalColorTensor947
import XuGap.NativeActualWordTransportNorm947
namespace XuGap.NativeActualReferenceLoopChord947
noncomputable section
open XuGap.NativeDonorColorCocycle947 XuGap.NativeDonorColorReality947 XuGap.NativeDonorColorBridge947
open XuGap.NativeDonorColorEntries947 XuGap.NativePhysicalColorTensor947
open XuGap.NativeActualLiftedFramePath947 XuGap.NativeActualWordDeckPath947
open XuGap.NativeActualWordTransportReflection947 XuGap.NativeActualBackLinkSU947
open XuGap.NativeReflectedPeriodizedEdge947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeActualDeckFrame947 XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947
open XuGap.NativePTransitions947 XuGap.NativePSU2947 XuGap.ActualNativeColorNorm
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeFinitePath XuGap.ActualNativeTorusWeight
open XuGap.ActualMagneticPathTransport XuGap.ActualMagneticSignedPaths

theorem actual_gridPath_donor (n:ℕ) (eps:ℝ) (base:Vec→U) (x:Grid n) (l:List Step):
    gridPath n (fun y a=>(colorLift (actualWordEdge n eps base y a):PhysSC→L[ℂ]PhysSC)) x l=
      colorAction ((finiteDonorWord n eps base x l:Units NativeDonorColorCocycle947.COp):NativeDonorColorCocycle947.COp):=by
  induction l generalizing x with
  | nil=>simp [gridPath,finiteDonorWord,colorAction_one]
  | cons a l ih=>
    simp only [gridPath,finiteDonorWord,Units.val_mul,colorAction_mul,ih]
    have h:(colorLift (actualWordEdge n eps base x a):PhysSC→L[ℂ]PhysSC)=
      colorAction ((donorAdHom (periodizedBackLink n (backLift n eps base) x a):Units NativeDonorColorCocycle947.COp):NativeDonorColorCocycle947.COp):=by
      unfold actualWordEdge
      rw [←colorAction_matrix,donorEntries_action]
      rfl
    rw [h]

theorem donor_colorAction_one:colorAction (donorAd (1:U))=1:=by rw [donorAd_one,colorAction_one]

theorem donor_colorAction_mul (u v:U):
    colorAction (donorAd (u*v))=colorAction (donorAd u)*colorAction (donorAd v):=by
  rw [donorAd_mul,colorAction_mul]

theorem donor_colorAction_norm (u:U) (hu:SU u):‖colorAction (donorAd u)‖≤1:=by
  apply (colorAction_norm _).trans
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
  rw [donorAd_isometry u hu,one_mul]

/-- The true physical closed reference loop operator after all
original vertex frame and endpoint deck factors. -/
theorem actual_reference_loop_operator (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U) (x:Grid n)
    (l:List Step) (hl:displacement stepVector l=0):
    gridPath n (fun y a=>(colorLift (actualWordEdge n eps base y a):PhysSC→L[ℂ]PhysSC)) x l=
      colorAction (donorAd (actualDeckFrame n base (representative x)))*
      colorAction (donorAd (referenceBackWord n eps (representative x) l))*
      colorAction (donorAd (actualDeckFrame n base (representative x))⁻¹):=by
  rw [actual_gridPath_donor,finite_donor_reference_loop n eps base x l hl,←map_inv]
  rw [←map_mul,←map_mul]
  change colorAction (donorAd ((actualDeckFrame n base (representative x))*
    referenceBackWord n eps (representative x) l*(actualDeckFrame n base (representative x))⁻¹))=_
  rw [donor_colorAction_mul,donor_colorAction_mul]

/-- Uniform physical loop chord from the actual reference loop
adjoint. Root frame is genuinely unitary, not assumed near identity. -/
theorem actual_reference_loop_chord (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (hb:∀ x,SU (base x)) (x:Grid n) (l:List Step)
    (hl:displacement stepVector l=0) (δ:ℝ)
    (hloop:‖colorAction (donorAd (referenceBackWord n eps (representative x) l))-1‖≤δ):
    ‖gridPath n (fun y a=>(colorLift (actualWordEdge n eps base y a):PhysSC→L[ℂ]PhysSC)) x l-1‖≤δ:=by
  rw [actual_reference_loop_operator n eps base x l hl]
  let g:=actualDeckFrame n base (representative x)
  let A:=colorAction (donorAd g)
  let C:=colorAction (donorAd g⁻¹)
  let R:=colorAction (donorAd (referenceBackWord n eps (representative x) l))
  have hg:SU g:=actualDeckFrame_SU n base hb _
  have ha:‖A‖≤1:=donor_colorAction_norm g hg
  have hc:‖C‖≤1:=donor_colorAction_norm g⁻¹ (SU_inv hg)
  have hAC:A*C=1:=by unfold A C;rw [←donor_colorAction_mul,mul_inv_cancel,donor_colorAction_one]
  have he:A*R*C-1=A*(R-1)*C:=by rw [mul_sub,sub_mul,mul_one,hAC]
  change ‖A*R*C-1‖≤δ
  rw [he]
  have hδ:0≤δ:=(norm_nonneg _).trans hloop
  exact (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    ((mul_le_mul ha hloop (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)))
    hc (norm_nonneg _) hδ).trans_eq (mul_one _))

end
end XuGap.NativeActualReferenceLoopChord947
#print axioms XuGap.NativeActualReferenceLoopChord947.actual_gridPath_donor
#print axioms XuGap.NativeActualReferenceLoopChord947.donor_colorAction_one
#print axioms XuGap.NativeActualReferenceLoopChord947.donor_colorAction_mul
#print axioms XuGap.NativeActualReferenceLoopChord947.donor_colorAction_norm
#print axioms XuGap.NativeActualReferenceLoopChord947.actual_reference_loop_operator
#print axioms XuGap.NativeActualReferenceLoopChord947.actual_reference_loop_chord
