import ActualOldRegisteredAllGaugeColorBlocksCoreUnified432
import OriginalActualPhysicalRowsBuild851

/-! Actual direct and secondary physical curvature/noise vectors
transform under the exact same color blocks, including raw VQ^-1.
This is full numerical e, not selected affine L/f. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {A:Type}[Fintype A]

theorem actualOldColorTransportSum432
    (L L':A→Matrix (Fin 3) (Fin 3) ℝ)(D:A→Matrix (Fin 3) (Fin 3) ℝ)
    (D0:Matrix (Fin 3) (Fin 3) ℝ)(x x':A→Fin 3→ℝ)
    (hL:∀q,L' q=D0*L q*(D q)ᵀ)(hx:∀q,x' q=D q*ᵥx q)
    (hD:∀q,(D q)ᵀ*D q=1):
    ∑q:A,L' q*ᵥx' q=D0*ᵥ(∑q:A,L q*ᵥx q):=by
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [hL,hx,mulVec_mulVec,Matrix.mul_assoc (D0*L q),hD,mul_one,←mulVec_mulVec]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S"=>actualOldDiagonalHistory432 steps
variable (hNM:N.val=step.L*M.val)(v:ActualPhysicalRowScalars)
variable (U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site M.val→SU2)
local notation "gf"=>fun x:Site N.val=>g (physicalParent (m:=M.val) step.L x)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v
  (actualOldLocalGaugeField432 gf U) (actualOldLocalGaugeField432 gf Ubar)
  (actualOldLocalGaugeField432 g W) (actualOldLocalGaugeField432 g Q) R

theorem actualOldNativeFaceGaugeK432{n:ℕ}[NeZero n](U:Config n)(g:Site n→SU2)
    (x:Site n)(i j:Fin 4):
    faceK (actualOldLocalGaugeField432 g U) x i j=Ad (g x)*ᵥfaceK U x i j:=by
  unfold faceK
  rw [actualOldLocalGaugePlaquette432,actualOldNativeCurvatureConjugate432]

theorem actualOldRegisteredFineGaugeVector432(p:F)(k:Fin 2):
    (fun a=>(Y).eval.fine (p,k,a))=Ad ((gf) p.1)*ᵥ(fun a=>(X).eval.fine (p,k,a)):=by
  by_cases hk:k=0
  · subst k
    simp only [Input.eval,physicalRows,registeredOrdinaryInput,if_true]
    rw [actualOldNativeFaceGaugeK432]
    funext a
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [Input.eval,physicalRows,registeredOrdinaryInput,hk,if_false]
    have h:=actualOldColorTransportSum432
      (fun q:F=>Matrix.of (fun a b=>(X).ell (p,a) (q,b)))
      (fun q:F=>Matrix.of (fun a b=>(Y).ell (p,a) (q,b)))
      (fun q:F=>Ad ((gf) q.1)) (Ad ((gf) p.1))
      (fun q:F=>faceK U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
      (fun q:F=>faceK (actualOldLocalGaugeField432 gf U) q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
      (fun q=>actualOldRegisteredEllGaugeColor432 steps step row v U Ubar W Q R g p q)
      (fun q=>actualOldNativeFaceGaugeK432 _ _ _ _ _)
      (fun q=>actualOldNativeAdjointRealLeft432 _)
    funext a
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply,Matrix.of_apply,registeredOrdinaryInput] using congrFun h a

theorem actualOldRegisteredCoarseGaugeVector432(p:C)(k:Fin 2):
    (fun a=>(Y).eval.coarse (p,k,a))=Ad (g p.1)*ᵥ(fun a=>(X).eval.coarse (p,k,a)):=by
  by_cases hk:k=0
  · subst k
    simp only [Input.eval,physicalRows,registeredOrdinaryInput,if_true]
    rw [actualOldNativeFaceGaugeK432]
    funext a
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [Input.eval,physicalRows,registeredOrdinaryInput,hk,if_false]
    have h:=actualOldColorTransportSum432
      (fun q:C=>Matrix.of (fun a b=>(X).ellc (p,a) (q,b)))
      (fun q:C=>Matrix.of (fun a b=>(Y).ellc (p,a) (q,b)))
      (fun q:C=>Ad (g q.1)) (Ad (g p.1))
      (fun q:C=>faceK W q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
      (fun q:C=>faceK (actualOldLocalGaugeField432 g W) q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
      (fun q=>actualOldRegisteredEllCoarseGaugeColor432 steps step row v U Ubar W Q R g p q)
      (fun q=>actualOldNativeFaceGaugeK432 _ _ _ _ _)
      (fun q=>actualOldNativeAdjointRealLeft432 _)
    funext a
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply,Matrix.of_apply,registeredOrdinaryInput] using congrFun h a

theorem actualOldRegisteredNoiseGaugeVector432(p:B):
    (fun a=>(Y).eval.noise (p,a))=Ad (g p.1)*ᵥ(fun a=>(X).eval.noise (p,a)):=by
  have h:(actualOldLocalGaugeField432 g W p)*(actualOldLocalGaugeField432 g Q p)⁻¹=
      g p.1*(W p*(Q p)⁻¹)*(g p.1)⁻¹:=by unfold actualOldLocalGaugeField432;group
  simp only [Input.eval,physicalRows,registeredOrdinaryInput]
  simp only [id_eq]
  rw [h,actualOldNativeCurvatureConjugate432]
  funext a
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldColorTransportSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFaceGaugeK432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredFineGaugeVector432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredCoarseGaugeVector432
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredNoiseGaugeVector432
