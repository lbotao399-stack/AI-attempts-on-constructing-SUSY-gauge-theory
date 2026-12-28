import XuGap.NativeActualWordDeckPath947
import XuGap.NativeActualBackLinkSU947
namespace XuGap.NativeActualLiftedFramePath947
noncomputable section
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeActualReflectedBackLink947 XuGap.NativeActualDeckFrame947
open XuGap.NativeMagneticSampling947 XuGap.NativeMagneticAdmissibleLift947
open XuGap.NativeActualWordBackCancellation947 XuGap.NativeActualWordDeckPath947
open XuGap.NativeActualBackLinkSU947 XuGap.NativeReflectedDeck947 XuGap.NativeReflectedGrid947
open XuGap.NativeSmoothBandRealDenom947 XuGap.ActualMagneticSignedPaths
open XuGap.ActualMagneticPathTransport XuGap.NativeDonorColorCocycle947

def referenceBack (n:ℕ) (eps:ℝ) (z:Alias) (a:Step):U:=
  if a.2 then (forwardReferenceLink eps (actualH n) a.1 (gridVec n z))⁻¹ else
    forwardReferenceLink eps (actualH n) a.1 (gridVec n (z-pstep a.1))

def referenceBackWord (n:ℕ) (eps:ℝ):Alias→List Step→U
  | _,[]=>1
  | z,a::l=>referenceBack n eps z a*referenceBackWord n eps (z+stepVector a) l

theorem referenceBack_SU (n:ℕ) (eps:ℝ) (z:Alias) (a:Step):SU (referenceBack n eps z a):=by
  rcases a with ⟨i,b⟩
  cases b
  · exact forwardReferenceLink_SU _ _ _ _
  · exact SU_inv (forwardReferenceLink_SU _ _ _ _)

theorem referenceBackWord_SU (n:ℕ) (eps:ℝ) (z:Alias) (l:List Step):SU (referenceBackWord n eps z l):=by
  induction l generalizing z with
  | nil=>simp [referenceBackWord,SU]
  | cons a l ih=>exact SU_mul (referenceBack_SU n eps z a) (ih _)

theorem backLift_frame (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (a:Step):
    backLift n eps base z a=actualDeckFrame n base z*referenceBack n eps z a*
      (actualDeckFrame n base (z+stepVector a))⁻¹:=by
  rcases a with ⟨i,b⟩
  cases b
  · have hv:stepVector (i,false)= -pstep i:=signed_step_opposite (i,true)
    simp only [backLift,referenceBack,Bool.false_eq_true,if_false,forwardLift,framedLink,hv]
    rw [show z+ -pstep i=z-pstep i by abel,sub_add_cancel]
  · simp only [backLift,referenceBack,if_true,forwardLift,framedLink]
    change (actualDeckFrame n base (z+pstep i)*forwardReferenceLink eps (actualH n) i (gridVec n z)*
      (actualDeckFrame n base z)⁻¹)⁻¹=
      actualDeckFrame n base z*(forwardReferenceLink eps (actualH n) i (gridVec n z))⁻¹*
        (actualDeckFrame n base (z+pstep i))⁻¹
    group

/-- The actual original rooted vertex frames telescope on the whole
lifted word. This is a group identity for the true sampled links,
not a replacement by a flat gauge history. -/
theorem liftedBackWord_frame (n:ℕ) (eps:ℝ) (base:Vec→U) (z:Alias) (l:List Step):
    liftedBackWord n eps base z l=actualDeckFrame n base z*referenceBackWord n eps z l*
      (actualDeckFrame n base (z+displacement stepVector l))⁻¹:=by
  induction l generalizing z with
  | nil=>simp [liftedBackWord,referenceBackWord,displacement]
  | cons a l ih=>
    simp only [liftedBackWord,referenceBackWord,displacement,List.map_cons,List.sum_cons,backLift_frame]
    rw [ih,←add_assoc]
    simp only [displacement]
    group

theorem finite_donor_reference_loop (n:ℕ) [NeZero n] (eps:ℝ) (base:Vec→U)
    (x:Grid n) (l:List Step) (hl:displacement stepVector l=0):
    finiteDonorWord n eps base x l=
      donorAdHom (actualDeckFrame n base (representative x))*
      donorAdHom (referenceBackWord n eps (representative x) l)*
      (donorAdHom (actualDeckFrame n base (representative x)))⁻¹:=by
  rw [finite_donor_closed_path n eps base x l hl,liftedBackWord_frame,hl,add_zero,map_mul,map_mul,map_inv]

end
end XuGap.NativeActualLiftedFramePath947
#print axioms XuGap.NativeActualLiftedFramePath947.referenceBack_SU
#print axioms XuGap.NativeActualLiftedFramePath947.referenceBackWord_SU
#print axioms XuGap.NativeActualLiftedFramePath947.backLift_frame
#print axioms XuGap.NativeActualLiftedFramePath947.liftedBackWord_frame
#print axioms XuGap.NativeActualLiftedFramePath947.finite_donor_reference_loop
