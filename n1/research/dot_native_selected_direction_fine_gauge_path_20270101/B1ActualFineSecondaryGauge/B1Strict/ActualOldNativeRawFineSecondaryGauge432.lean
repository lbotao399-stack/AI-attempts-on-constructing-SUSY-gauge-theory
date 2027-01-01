import ActualOldRegisteredSameLevelGaugeCoreUnified432
import OriginalActualPhysicalRowsBuild851
import OriginalActualEnergyOccurrence851
/-! Exact arbitrary local fine gauge invariance of the literal finite-cut
registered physical fine base and complete raw six-row sum, when
the actual coarse held V and predictor Q remain fixed. Uses actual
finite canonical ell color blocks and exact compact plaquette
chord/retained mask. No infinite-cover or M/N isometry assumption. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualEnergyOccurrence851
open scoped BigOperators Matrix
open Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
theorem actualOldNativeRegisteredOrthogonalSquared432(g:SU2)(v:Fin 3→ℝ):
    (∑a:Fin 3,((actualOldNativeAdjointReal432 g*ᵥv) a)^2)=∑a:Fin 3,(v a)^2:=by
  let R:=actualOldNativeAdjointReal432 g
  simp_rw [pow_two]
  change (R*ᵥv)⬝ᵥ(R*ᵥv)=v⬝ᵥv
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.mulVec_mulVec,actualOldNativeAdjointRealLeft432,Matrix.one_mulVec]

theorem actualOldNativeRawGaugeColorSum432
    {A:Type}[Fintype A](L L':A→Matrix (Fin 3) (Fin 3) ℝ)(D:A→Matrix (Fin 3) (Fin 3) ℝ)
    (D0:Matrix (Fin 3) (Fin 3) ℝ)(x x':A→Fin 3→ℝ)
    (hL:∀q,L' q=D0*L q*(D q)ᵀ)(hx:∀q,x' q=D q*ᵥx q)
    (hD:∀q,(D q)ᵀ*D q=1):
    ∑q:A,L' q*ᵥx' q=D0*ᵥ(∑q:A,L q*ᵥx q):=by
  rw [Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [hL,hx,mulVec_mulVec,Matrix.mul_assoc (D0*L q),hD,mul_one,←mulVec_mulVec]

variable {N M:ℕ+}
local instance b1RawGaugeNW9450 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawGaugeMW9450 : NeZero M.val:=⟨M.ne_zero⟩
local notation "Ad"=>actualOldNativeAdjointReal432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(g:Site N.val→SU2)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y"=>registeredOrdinaryInput S step row v (actualOldLocalGaugeField432 g U) Ubar W Q R

theorem actualOldNativeRawFaceGaugeK432{n:ℕ}[NeZero n](U:Config n)(g:Site n→SU2)
    (x:Site n)(i j:Fin 4):
    faceK (actualOldLocalGaugeField432 g U) x i j=Ad (g x)*ᵥfaceK U x i j:=by
  unfold faceK
  rw [actualOldLocalGaugePlaquette432,actualOldNativeCurvatureConjugate432]

theorem actualOldNativeRegisteredFineSecondaryGauge432(p:F):
    (fun a=>(Y).eval.fine (p,1,a))=Ad (g p.1)*ᵥ(fun a=>(X).eval.fine (p,1,a)):=by
  have h:=actualOldNativeRawGaugeColorSum432
    (fun q:F=>Matrix.of (fun a b=>(X).ell (p,a) (q,b)))
    (fun q:F=>Matrix.of (fun a b=>(Y).ell (p,a) (q,b)))
    (fun q:F=>Ad (g q.1)) (Ad (g p.1))
    (fun q:F=>faceK U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
    (fun q:F=>faceK (actualOldLocalGaugeField432 g U) q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))
    (fun q=>actualOldRegisteredFineEllGaugeBlock432 S step row v U Ubar W Q g R p q)
    (fun q=>actualOldNativeRawFaceGaugeK432 _ _ _ _ _)
    (fun q=>actualOldNativeAdjointRealLeft432 _)
  funext a
  change ((Y).ell*ᵥ(fun q:F×Fin 3=>faceK (actualOldLocalGaugeField432 g U) q.1.1
    (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2)) (p,a)=
    (Ad (g p.1)*ᵥ(fun b:Fin 3=>((X).ell*ᵥ(fun q:F×Fin 3=>faceK U q.1.1
      (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) q.2)) (p,b))) a
  simpa only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply,Matrix.of_apply] using congrFun h a

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineSecondaryGauge432
