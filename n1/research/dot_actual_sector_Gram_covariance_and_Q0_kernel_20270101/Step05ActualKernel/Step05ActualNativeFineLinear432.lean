import Step05ActualNativeFineClassicalUnified432
import Step05ActualNativeJointBondField432
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! First fine coefficients are the actual linear native curl and
the exact absolute ell lift of that curl. Linearity uses absolute
summability under the same original admitted history. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "A" => RawTopPhysicalPotential432 N.val

theorem rawTopNativeSignedPotentialAdd432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(u v:A):
    rawTopOrdinarySignedPotential432 N cut center h (u+v)=
      rawTopOrdinarySignedPotential432 N cut center h u+rawTopOrdinarySignedPotential432 N cut center h v:=by
  funext e c
  unfold rawTopOrdinarySignedPotential432
  split <;> simp_all [add_comm]

theorem rawTopNativeSignedPotentialSMul432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(t:ℝ)(u:A):
    rawTopOrdinarySignedPotential432 N cut center h (t • u)=
      t • rawTopOrdinarySignedPotential432 N cut center h u:=by
  funext e c
  unfold rawTopOrdinarySignedPotential432
  split <;> simp_all [add_comm]

theorem rawTopNativeFineCurlAdd432(u v:A)(x:Site N.val)(i j:Fin 4)(c:Fin 3):
    curl (fun e=>(u+v) e c) x i j=curl (fun e=>u e c) x i j+curl (fun e=>v e c) x i j:=by
  simp [curl]
  ring

theorem rawTopNativeFineCurlSMul432(t:ℝ)(u:A)(x:Site N.val)(i j:Fin 4)(c:Fin 3):
    curl (fun e=>(t • u) e c) x i j=t*curl (fun e=>u e c) x i j:=by
  simp [curl,smul_eq_mul]
  ring

def rawTopNativeFineLinearF432(e:Site N.val×HistTwo×Fin 3):A→ₗ[ℝ]ℝ where
  toFun u:=rawTopOrdinaryPhysicalFineTaylorF432 N u e 1
  map_add' u v:=by
    simp only [rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432]
    exact rawTopNativeFineCurlAdd432 N u v _ _ _ _
  map_smul' t u:=by
    simp only [rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432]
    exact rawTopNativeFineCurlSMul432 N t u _ _ _ _

theorem rawTopNativeFineEllLeafSummable432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(e:Site N.val×HistTwo×Fin 3)(u:A)
    (hcap:∀q:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q|))
    (q:HistTwo):
    Summable (fun z:LiftVector=>rawTopOriginalEllCoeff432 steps row z e.2.1 q*
      rawTopPhysicalCovFaceCoeff432 u e.1 (canonicalRoute z) (orderedFaceAxis q 0) (orderedFaceAxis q 1) 1 e.2.2):=by
  let B:=∑x:Site N.val,|curl (fun l=>u l e.2.2) x (orderedFaceAxis q 0) (orderedFaceAxis q 1)|
  apply Summable.of_norm_bounded ((hcap q).mul_right B)
  intro z
  rw [Real.norm_eq_abs,abs_mul,rawTopPhysicalCovFaceCoeffOne432]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  dsimp [B]
  exact Finset.single_le_sum (f:=fun x:Site N.val=>|curl (fun l=>u l e.2.2) x (orderedFaceAxis q 0) (orderedFaceAxis q 1)|) (fun x _=>abs_nonneg _) (Finset.mem_univ _)

theorem rawTopNativeFineEllSummable432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(e:Site N.val×HistTwo×Fin 3)(u:A)
    (hcap:∀q:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q|)):
    Summable (fun z:LiftVector=>∑q:HistTwo,rawTopOriginalEllCoeff432 steps row z e.2.1 q*
      rawTopPhysicalCovFaceCoeff432 u e.1 (canonicalRoute z) (orderedFaceAxis q 0) (orderedFaceAxis q 1) 1 e.2.2):=by
  classical
  let f:=fun q:HistTwo=>fun z:LiftVector=>rawTopOriginalEllCoeff432 steps row z e.2.1 q*
      rawTopPhysicalCovFaceCoeff432 u e.1 (canonicalRoute z) (orderedFaceAxis q 0) (orderedFaceAxis q 1) 1 e.2.2
  have hs (S:Finset HistTwo):Summable (fun z=>∑q∈S,f q z):=by
    induction S using Finset.induction_on with
    | empty=>simp
    | @insert q S hq ih=>
      simp only [Finset.sum_insert hq]
      exact (rawTopNativeFineEllLeafSummable432 N steps row e u hcap q).add ih
  exact hs Finset.univ

def rawTopNativeFineLinearE432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(e:Site N.val×HistTwo×Fin 3)
    (hcap:∀q:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q|)):A→ₗ[ℝ]ℝ where
  toFun u:=rawTopOrdinaryPhysicalFineTaylorE432 N steps row u e 1
  map_add' u v:=by
    simp only [rawTopOrdinaryPhysicalFineTaylorE432,rawTopPhysicalCovFaceCoeffOne432,
      rawTopNativeFineCurlAdd432,mul_add,Finset.sum_add_distrib]
    rw [Summable.tsum_add]
    · simpa only [rawTopPhysicalCovFaceCoeffOne432] using rawTopNativeFineEllSummable432 N steps row e u hcap
    · simpa only [rawTopPhysicalCovFaceCoeffOne432] using rawTopNativeFineEllSummable432 N steps row e v hcap
  map_smul' t u:=by
    simp only [rawTopOrdinaryPhysicalFineTaylorE432,rawTopPhysicalCovFaceCoeffOne432,
      rawTopNativeFineCurlSMul432,smul_eq_mul]
    simp_rw [mul_left_comm _ t _,←Finset.mul_sum,tsum_mul_left]
    rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineLinearF432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFineLinearE432
