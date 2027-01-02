import Step05ActualNativePhysicalAllDegreeBasisPolynomial432
import Step05ActualNativeFinePolarRootTensor432
import Step05ActualNativeEllPolarizedLiteral432
import Step05ActualNativePhysicalEllMultivarSmoothFour432

/-! The original direct F and transported E physical rows reconstruct
their actual same numbered Taylor polynomials through order four. The
transported row uses its actual analytic cover and actual full C4 germ,
not a fitted finite row. -/
set_option maxHeartbeats 750000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator NNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val

theorem rawTopNativeActualFineFAllBasisPolynomial432(A:V)(x:Site N.val)(p:HistTwo)(c:Fin 3)(k:ℕ)(hk:k≤4):
    rawTopPhysicalFaceCoeff432 A x (orderedFaceAxis p 0) (orderedFaceAxis p 1) k c=
      ∑q:Fin k→S,rawTopNativeFinePolarTensor432 p c x q*∏t:Fin k,A (q t).1 (q t).2:=by
  rw [←rawTopNativePhysicalCovNilCoeff432]
  have h:=rawTopNativeActualCovFaceAllBasisPolynomial432 A x [] (orderedFaceAxis p 0) (orderedFaceAxis p 1) c k hk
  simpa only [rawTopNativePhysicalCovNilCoeff432,rawTopNativeFinePolarTensor432] using h

theorem rawTopNativeActualFineEDiagonal432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:V)(x:Site N.val)(p:HistTwo)(c:Fin 3)(k:ℕ)(hk:k≤4):
    (iteratedFDeriv ℝ k (fun B:V=>rawTopNativeGroupEllValue432 N steps row (rawTopPhysicalRealFrame432 B 1) x p c)
      0 (fun _=>A))/(k.factorial:ℝ)=rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,c) k:=by
  let f:=fun B:V=>rawTopNativeGroupEllValue432 N steps row (rawTopPhysicalRealFrame432 B 1) x p c
  have hf:ContDiffAt ℝ k f 0:=(rawTopNativeActualEllMultivarSmoothFour432 N J steps hA hJ κmin hmin hκ row hRow x p c).of_le (by exact_mod_cast hk)
  have hline:(fun s:ℝ=>f (s•A))=rawTopOriginalActualEllValue432 N steps row A (x,p,c):=by
    funext s
    rw [rawTopNativeGroupEllRealRead432]
    have hU:rawTopPhysicalRealFrame432 (s•A) 1=rawTopPhysicalRealFrame432 A s:=by
      funext e
      simp [rawTopPhysicalRealFrame432,Pi.smul_apply,smul_eq_mul]
    unfold f
    rw [hU]
  rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 f A k hf,hline]
  let u:=actualOldHistUniformContourWidth432 J κmin row/4
  let B:=1+∑l:Link N.val,‖rawTopPhysicalStoredMatrix432 A l‖
  have hB:0<B:=by dsimp [B];positivity
  have hBound(l:Link N.val):‖rawTopPhysicalStoredMatrix432 A l‖≤B:=by
    have h:=Finset.single_le_sum (s:=(Finset.univ:Finset (Link N.val)))
      (f:=fun l=>‖rawTopPhysicalStoredMatrix432 A l‖) (fun l _=>norm_nonneg _) (Finset.mem_univ l)
    dsimp [B]
    linarith
  have hu:0<u:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow p p).1
  let r:NNReal:=⟨u/(4*B),by positivity⟩
  have hr:0<r:=by exact_mod_cast (show 0<u/(4*B) by positivity)
  have hrB:2*(r:ℝ)*B≤u:=by
    change 2*(u/(4*B))*B≤u
    have he:2*(u/(4*B))*B=u/2:=by field_simp;ring
    rw [he]
    linarith
  exact rawTopOriginalUniformEllPhysicalDerivative432 N J steps hA hJ κmin hmin hκ row hRow A (x,p,c) B r hB.le hr hBound hrB k

theorem rawTopNativeActualFineEAllBasisPolynomial432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:V)(x:Site N.val)(p:HistTwo)(c:Fin 3)(k:ℕ)(hk:k≤4):
    rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,c) k=
      ∑q:Fin k→S,rawTopNativeEllPolarizedTensor432 steps row p c x q*∏t:Fin k,A (q t).1 (q t).2:=by
  classical
  let f:=fun B:V=>rawTopNativeGroupEllValue432 N steps row (rawTopPhysicalRealFrame432 B 1) x p c
  let M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ:=(k.factorial:ℝ)⁻¹ • (iteratedFDeriv ℝ k f 0).toMultilinearMap
  have hM(B:V):M (fun _=>B)=rawTopOrdinaryPhysicalFineTaylorE432 N steps row B (x,p,c) k:=by
    change (k.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ k f 0 (fun _=>B)=_
    rw [←div_eq_inv_mul]
    exact rawTopNativeActualFineEDiagonal432 N J steps hA hJ κmin hmin hκ row hRow B x p c k hk
  have h:=rawTopNativeDiagonalPolynomialReceiver432 M
    (fun B:V=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row B (x,p,c) k) hM
    rawTopNativePhysicalJetBasis432 (fun q:S=>A q.1 q.2) A
    (rawTopNativePhysicalBasisExpansion432 A).symm
  rw [h]
  simp_rw [rawTopNativeEllPolarTensorLiteral432 N J steps hA hJ κmin hmin hκ row hRow (x,p,c)]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineFAllBasisPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineEDiagonal432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFineEAllBasisPolynomial432
