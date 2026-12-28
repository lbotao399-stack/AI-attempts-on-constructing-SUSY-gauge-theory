import XuGap.NativeActualPlaquetteFundamental947
import XuGap.NativeActualReferenceLoopChord947
namespace XuGap.NativeActualPlaquetteBound947
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeActualPlaquetteGeometry947 XuGap.NativeActualPlaquetteRoute947
open XuGap.NativeActualPlaquetteFundamental947 XuGap.NativeActualLiftedFramePath947
open XuGap.NativeActualReflectedBackLink947 XuGap.NativeActualReferenceLoopChord947
open XuGap.NativeActualDeckFrame947 XuGap.NativeActualBackLinkSU947
open XuGap.NativeActualWordDeckPath947 XuGap.NativeMagneticSampleOperator947
open XuGap.NativeSmoothBandRealDenom947 XuGap.ActualMagneticPathTransport
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947
open XuGap.NativeActualWordTransportReflection947 XuGap.NativeDonorColorBridge947
open XuGap.NativePhysicalColorTensor947 XuGap.ActualNativeSpinColorLift XuGap.ActualNativeFinitePath
open XuGap.ActualMagneticSignedPaths
export XuGap.NativeActualPlaquetteFundamental947 (plaquetteWord plaquetteWord_zero actualH_bounds reference_plaquette_uniform_fundamental donor_colorAction_chord)

/-- Original common lifted fundamental plaquette chord. This
retains SU2 center information needed for the original ordinary
Lie-coordinate curvature k(U), before taking the adjoint. -/
theorem actual_lifted_reference_loop_chord (n:ℕ) (eps:ℝ) (base:Vec→U)
    (hb:∀ x,SU (base x)) (z:Alias) (l:List Step) (hl:displacement stepVector l=0):
    ‖((liftedBackWord n eps base z l:U):NativePTransitions947.Mat)-1‖≤
      ‖((referenceBackWord n eps z l:U):NativePTransitions947.Mat)-1‖:=by
  rw [liftedBackWord_frame,hl,add_zero]
  let g:=actualDeckFrame n base z
  let r:=referenceBackWord n eps z l
  have hg:SU g:=actualDeckFrame_SU n base hb z
  have hu:‖(g:Mat)‖≤1:=(unitary_opNorm _ hg.1).le
  have hv:‖((g⁻¹:U):Mat)‖≤1:=(unitary_opNorm _ (SU_inv hg).1).le
  change ‖(g:Mat)*(r:Mat)*((g⁻¹:U):Mat)-1‖≤‖(r:Mat)-1‖
  have he:(g:Mat)*(r:Mat)*((g⁻¹:U):Mat)-1=
      (g:Mat)*((r:Mat)-1)*((g⁻¹:U):Mat):=by
    rw [mul_sub,sub_mul,mul_one]
    have hgi:(g:Mat)*((g⁻¹:U):Mat)=1:=g.val_inv
    rw [hgi]
  rw [he]
  have h1:‖(g:Mat)*((r:Mat)-1)‖≤‖(r:Mat)-1‖:=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (one_mul _))
  exact (norm_mul_le _ _).trans ((mul_le_mul h1 hv (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

theorem actual_lifted_plaquette_uniform (eps:ℝ):
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) [NeZero n],∀ base:Vec→U,
      (∀ x,SU (base x))→∀ x:Grid n,∀ a b:Step,
      ‖((liftedBackWord n eps base (representative x) (plaquetteWord a b):U):NativePTransitions947.Mat)-1‖≤
        C*(actualH n)^2:=by
  obtain ⟨C,hC,hloop⟩:=reference_plaquette_uniform_fundamental eps
  refine ⟨C,hC,?_⟩
  intro n inst base hb x a b
  exact (actual_lifted_reference_loop_chord n eps base hb (representative x) (plaquetteWord a b)
    (plaquetteWord_zero a b)).trans (hloop n x a b)

set_option maxHeartbeats 2000000 in
theorem actual_reference_plaquette_from_fundamental (n:ℕ) [NeZero n] (eps:ℝ)
    (base:Vec→U) (hb:∀ x,SU (base x)) (x:Grid n) (a b:Step) (D:ℝ)
    (hD:‖((referenceBackWord n eps (representative x) (plaquetteWord a b):U):NativePTransitions947.Mat)-1‖≤D):
    ‖gridPath n (fun y d=>(colorLift (actualWordEdge n eps base y d):PhysSC→L[ℂ]PhysSC))
      x (plaquetteWord a b)-1‖≤16*D:=by
  let w:=referenceBackWord n eps (representative x) (plaquetteWord a b)
  have hw:SU w:=referenceBackWord_SU n eps (representative x) (plaquetteWord a b)
  have hD':‖(w:Mat)-1‖≤D:=hD
  have hmul:16*‖(w:Mat)-1‖≤16*D:=mul_le_mul_of_nonneg_left hD' (by norm_num)
  have hc:‖colorAction (donorAd w)-1‖≤16*D:=(donor_colorAction_chord w hw).trans hmul
  apply actual_reference_loop_chord n eps base hb x (plaquetteWord a b) (plaquetteWord_zero a b)
  exact hc

set_option maxHeartbeats 2000000 in
theorem actual_reference_plaquette_uniform (eps:ℝ):
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) [NeZero n],∀ base:Vec→U,
      (∀ x,SU (base x))→∀ x:Grid n,∀ a b:Step,
      ‖gridPath n (fun y d=>(colorLift (actualWordEdge n eps base y d):PhysSC→L[ℂ]PhysSC))
        x (plaquetteWord a b)-1‖≤C*(actualH n)^2:=by
  obtain ⟨C,hC,hloop⟩:=reference_plaquette_uniform_fundamental eps
  refine ⟨16*C,by positivity,?_⟩
  intro n inst base hb x a b
  exact (actual_reference_plaquette_from_fundamental n eps base hb x a b (C*(actualH n)^2) (hloop n x a b)).trans_eq (by ring)

end
end XuGap.NativeActualPlaquetteBound947
#print axioms XuGap.NativeActualPlaquetteBound947.actual_lifted_reference_loop_chord
#print axioms XuGap.NativeActualPlaquetteBound947.actual_lifted_plaquette_uniform
#print axioms XuGap.NativeActualPlaquetteBound947.actual_reference_plaquette_from_fundamental
#print axioms XuGap.NativeActualPlaquetteBound947.actual_reference_plaquette_uniform
