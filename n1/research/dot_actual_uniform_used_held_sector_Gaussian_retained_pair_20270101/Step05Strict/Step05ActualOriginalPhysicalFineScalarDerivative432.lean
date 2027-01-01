import Step05ActualOriginalPhysicalChordAnalytic432
import Step05ActualOriginalColorSquareSemantic432
import Step05ActualOriginalOrdinaryFineCoefficientRegression432Rebound

/-! Semantic full actual ordinary unmasked fine scalar: direct
physical half-chord plus true full lifted E row square. Its real
parameter Taylor coefficients through degree4 equal the same
native direct P3/P4 coefficient source, before normalized noise
and inherited history terms. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopOriginalPhysicalFineFaceScalar432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)(x:Site N.val)(p:HistTwo)(w:ℝ):ℝ:=
  row.cdfine*(rawTopOriginalActualChordValue432 N A x p w/2)+
    rawTopActualColorSquareValue432 (fun a=>rawTopOriginalActualEllValue432 N steps row A (x,p,a)) w/2

def rawTopOriginalPhysicalFineScalar432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)(w:ℝ):ℝ:=
  ∑x:Site N.val,∑p:HistTwo,rawTopOriginalPhysicalFineFaceScalar432 N steps row A x p w

variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(B:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)
    (hBound:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (hu:2*(r:ℝ)*B≤actualOldHistUniformContourWidth432 J κmin row/4)
include J hA hJ κmin hmin hκ hRow B r hB hr hBound hu

theorem rawTopActualOriginalFineFaceScalarAnalytic432(x:Site N.val)(p:HistTwo):
    AnalyticAt ℝ (rawTopOriginalPhysicalFineFaceScalar432 N steps row A x p) 0:=by
  have hs:=rawTopOriginalActualChordAnalytic432 N A x p
  have hE:=rawTopActualColorSquareAnalytic432
    (fun a=>rawTopOriginalActualEllValue432 N steps row A (x,p,a))
    (fun a=>rawTopActualOriginalEAnalytic432 N J steps hA hJ κmin hmin hκ row hRow
      A (x,p,a) B r hB hr hBound hu)
  exact (analyticAt_const.mul hs.div_const).add hE.div_const

theorem rawTopActualOriginalFineFaceScalarTaylor432(x:Site N.val)(p:HistTwo)(k:ℕ)(hk:k≤4):
    rawTopNormalizedTaylor432 (rawTopOriginalPhysicalFineFaceScalar432 N steps row A x p) k=
      row.cdfine*rawTopPhysicalWilsonHalfCoeff432
        (fun l a=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,a) l) k+
      rawTopPhysicalColorSquareCoeff432
        (fun l a=>rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,a) l) k/2:=by
  let s:=rawTopOriginalActualChordValue432 N A x p
  let F:=fun a:Fin 3=>rawTopOriginalActualFineFValue432 N A (x,p,a)
  let E:=fun a:Fin 3=>rawTopOriginalActualEllValue432 N steps row A (x,p,a)
  have hs:AnalyticAt ℝ s 0:=rawTopOriginalActualChordAnalytic432 N A x p
  have hF:∀a,AnalyticAt ℝ (F a) 0:=fun a=>rawTopActualOriginalFAnalytic432 N A (x,p,a)
  have hE:∀a,AnalyticAt ℝ (E a) 0:=fun a=>rawTopActualOriginalEAnalytic432 N J steps hA hJ κmin hmin hκ row hRow
    A (x,p,a) B r hB hr hBound hu
  have hEs:=rawTopActualColorSquareAnalytic432 E hE
  have hrel:∀t,rawTopActualColorSquareValue432 F t=s t-s t^2/4:=by
    intro t
    have h:=curvature_chord_exact (rawTopPositiveSquareGroup432 (rawTopPhysicalRealFrame432 A t) x
      (orderedFaceAxis p 0) (orderedFaceAxis p 1))
    unfold rawTopActualColorSquareValue432 F s rawTopOriginalActualFineFValue432 rawTopOriginalActualChordValue432
    rw [←pow_mul]
    simpa [pow_two] using h
  obtain ⟨h0,h1⟩:=rawTopOriginalActualChordOrder432 N A x p
  have hW:=rawTopActualWilsonHalfTaylor432 s F hs hF hrel h0 h1 k hk
  have hEc:=rawTopActualColorSquareTaylor432 E hE k
  have hFc:∀l a,rawTopNormalizedTaylor432 (F a) l=rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,a) l:=by
    intro l a
    rw [rawTopNormalizedTaylorEq432]
    exact rawTopOriginalActualFineFDerivative432 N A (x,p,a) 1 (by norm_num) l
  have hEi:∀l a,rawTopNormalizedTaylor432 (E a) l=rawTopOrdinaryPhysicalFineTaylorE432 N steps row A (x,p,a) l:=by
    intro l a
    rw [rawTopNormalizedTaylorEq432]
    exact rawTopOriginalUniformEllPhysicalDerivative432 N J steps hA hJ κmin hmin hκ row hRow
      A (x,p,a) B r hB hr hBound hu l
  change rawTopNormalizedTaylor432 ((fun t=>row.cdfine*(s t/2))+(fun t=>rawTopActualColorSquareValue432 E t/2)) k=_
  have hs2:AnalyticAt ℝ (fun t=>s t/2) 0:=hs.div_const
  have hE2:AnalyticAt ℝ (fun t=>rawTopActualColorSquareValue432 E t/2) 0:=hEs.div_const
  have hcd:AnalyticAt ℝ (fun t=>row.cdfine*(s t/2)) 0:=analyticAt_const.mul hs2
  rw [rawTopNormalizedTaylorAdd432 (fun t=>row.cdfine*(s t/2)) (fun t=>rawTopActualColorSquareValue432 E t/2) k hcd.contDiffAt hE2.contDiffAt,
    rawTopNormalizedTaylorScalar432 _ _ k hs2.contDiffAt,hW]
  have he2:rawTopNormalizedTaylor432 (fun t=>rawTopActualColorSquareValue432 E t/2) k=
      rawTopNormalizedTaylor432 (rawTopActualColorSquareValue432 E) k/2:=by
    simp only [div_eq_inv_mul]
    exact rawTopNormalizedTaylorScalar432 _ _ k hEs.contDiffAt
  rw [he2,hEc]
  simp_rw [hFc,hEi]

theorem rawTopActualOriginalFineScalarTaylor432(k:ℕ)(hk:k≤4):
    rawTopNormalizedTaylor432 (rawTopOriginalPhysicalFineScalar432 N steps row A) k=
      rawTopOriginalNativeFineCoefficient432 N steps row A k:=by
  unfold rawTopOriginalPhysicalFineScalar432 rawTopOriginalNativeFineCoefficient432
  rw [rawTopNormalizedTaylorSum432 _ k (fun x=>
    (Finset.analyticAt_fun_sum _ (fun p _=>rawTopActualOriginalFineFaceScalarAnalytic432
      N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu x p)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [rawTopNormalizedTaylorSum432 _ k (fun p=>(rawTopActualOriginalFineFaceScalarAnalytic432
    N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu x p).contDiffAt)]
  apply Finset.sum_congr rfl
  intro p hp
  exact rawTopActualOriginalFineFaceScalarTaylor432 N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu x p k hk

theorem rawTopActualOriginalFineScalarP3_432:
    iteratedFDeriv ℝ 3 (rawTopOriginalPhysicalFineScalar432 N steps row A) 0 (fun _=>1)/
      (Nat.factorial 3:ℝ)=rawTopOrdinaryFineP3Channel432 N steps row A:=by
  rw [←rawTopNormalizedTaylorEq432,
    rawTopActualOriginalFineScalarTaylor432 N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu 3 (by decide)]
  exact rawTopOriginalNativeFineCubicCoefficient432 N steps row A

theorem rawTopActualOriginalFineScalarP4_432:
    iteratedFDeriv ℝ 4 (rawTopOriginalPhysicalFineScalar432 N steps row A) 0 (fun _=>1)/
      (Nat.factorial 4:ℝ)=rawTopOrdinaryFineP4Channel432 N steps row A:=by
  rw [←rawTopNormalizedTaylorEq432,
    rawTopActualOriginalFineScalarTaylor432 N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu 4 (by decide)]
  exact rawTopOriginalNativeFineQuarticCoefficient432 N steps row A

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalFineFaceScalarAnalytic432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalFineFaceScalarTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalFineScalarTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalFineScalarP3_432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalFineScalarP4_432
