import Step05ActualNativeEllPolarizedCover432
import Step05ActualNativeEllFixedCoeffAbs432

/-! Exact original ell Taylor-row polarization is the literal
cover of actual transported face polarizations. The absolutely
convergent subset sums commute with the full lifted roster, keeping
all repeated numbered slots and the original coefficient. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance ellPolarLitN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val
local notation "S" => RawTopNativePhysicalJetSlot432 N.val

theorem rawTopNativeEllPolarTensorLiteral432{k:ℕ}
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (e:Site N.val×HistTwo×Fin 3)(v:Fin k→S):
    rawTopNativePhysicalPolarized432
      (fun A:V=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e k)
      (fun t=>rawTopNativePhysicalJetBasis432 (v t))=
      rawTopNativeEllPolarizedTensor432 steps row e.2.1 e.2.2 e.1 v:=by
  classical
  let I:=HistTwo×LiftVector
  let A:=fun U:Finset (Fin k)=>fun (l:Link N.val)(c:Fin 3)=>∑t∈U,rawTopNativePhysicalJetBasis432 (v t) l c
  let C:=fun z:I=>rawTopOriginalEllCoeff432 steps row z.2 e.2.1 z.1
  let F:=fun U:Finset (Fin k)=>fun z:I=>C z*rawTopPhysicalCovFaceCoeff432 (A U) e.1 (canonicalRoute z.2)
    (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k e.2.2
  have hFs(U:Finset (Fin k))(q:HistTwo):Summable (fun z:LiftVector=>|F U (q,z)|):=
    rawTopNativeEllFixedCoeffAbs432 N J steps hA hJ κmin hmin hκ row hRow (A U) e q k
  have hF(U:Finset (Fin k)):Summable (fun z:I=>|F U z|):=
    (summable_prod_of_nonneg (fun z=>abs_nonneg _)).mpr ⟨hFs U,(hasSum_fintype _).summable⟩
  have hFn(U:Finset (Fin k)):Summable (F U):=(hF U).of_norm
  have hE(U:Finset (Fin k)):
      rawTopOrdinaryPhysicalFineTaylorE432 N steps row (A U) e k=∑'z:I,F U z:=by
    have hFlip:Summable (fun p:LiftVector×HistTwo=>F U (p.2,p.1)) :=
      (hFn U).comp_injective (i:=fun p:LiftVector×HistTwo=>(p.2,p.1)) (fun p q h=>Prod.ext
        (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hSwap: (∑'z:I,F U z)=∑'p:LiftVector×HistTwo,F U (p.2,p.1):=
      ((Equiv.prodComm HistTwo LiftVector).tsum_eq (fun p:LiftVector×HistTwo=>F U (p.2,p.1)))
    rw [hSwap,hFlip.tsum_prod]
    unfold rawTopOrdinaryPhysicalFineTaylorE432
    simp only [tsum_fintype]
    rfl
  unfold rawTopNativePhysicalPolarized432
  change (∑U:Finset (Fin k),(-1:ℝ)^(k-U.card)*rawTopOrdinaryPhysicalFineTaylorE432 N steps row (A U) e k)/_ =_
  simp_rw [hE,←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun U _=>(hFn U).mul_left ((-1:ℝ)^(k-U.card))),div_eq_mul_inv,←tsum_mul_right]
  unfold rawTopNativeEllPolarizedTensor432
  apply tsum_congr
  intro z
  unfold rawTopNativeEllPolarizedCover432 rawTopNativePhysicalPolarized432
  dsimp only [F,C,A]
  rw [div_eq_mul_inv]
  have h:∑U:Finset (Fin k),(-1:ℝ)^(k-U.card)*
      (rawTopOriginalEllCoeff432 steps row z.2 e.2.1 z.1*
        rawTopPhysicalCovFaceCoeff432 (fun l c=>∑t∈U,rawTopNativePhysicalJetBasis432 (v t) l c)
          e.1 (canonicalRoute z.2) (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k e.2.2)=
      ∑U:Finset (Fin k),rawTopOriginalEllCoeff432 steps row z.2 e.2.1 z.1*
        ((-1:ℝ)^(k-U.card)*rawTopPhysicalCovFaceCoeff432
          (fun l c=>∑t∈U,rawTopNativePhysicalJetBasis432 (v t) l c)
          e.1 (canonicalRoute z.2) (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1) k e.2.2):=by
      exact Finset.sum_congr rfl (fun U _=>by ring)
  rw [h,←Finset.mul_sum]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeEllPolarTensorLiteral432
