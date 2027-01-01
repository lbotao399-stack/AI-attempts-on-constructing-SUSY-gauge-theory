import Step05ActualNativeSignedFineGroupGauge432
import Step05ActualNativeRadialFineScalar432

/-! True signed ordinary complete unmasked fine scalar average.
The exact native signed affine site map and negative predecessor
read preserve the same physical link bound. Both derivatives now
match the actual full ordinary P3/P4 averaged source, not just a
single channel. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopOriginalSignedStoredBound432(A:RawTopPhysicalPotential432 N.val)(B:ℝ)
    (hB:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)(e:Link N.val):
    ‖rawTopPhysicalStoredMatrix432 (rawTopOrdinarySignedPotential432 N cut center h A) e‖≤B:=by
  let x:=rawTopOrdinarySignedNativeSite432 N cut center h e.1
  let j:=h.1 e.2
  by_cases he:h.2 e.2=true
  · change ‖∑a:Fin 3,(rawTopOrdinarySignedPotential432 N cut center h A e a:ℂ) • colorBasis a‖≤B
    simpa [rawTopOrdinarySignedPotential432,he,rawTopPhysicalStoredMatrix432,x,j] using hB (x,j)
  · change ‖∑a:Fin 3,(rawTopOrdinarySignedPotential432 N cut center h A e a:ℂ) • colorBasis a‖≤B
    simpa [rawTopOrdinarySignedPotential432,he,rawTopPhysicalStoredMatrix432,x,j,Finset.sum_neg_distrib] using hB (retreat x j,j)

variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(B:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)
    (hBound:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (hu:2*(r:ℝ)*B≤actualOldHistUniformContourWidth432 J κmin row/4)
include J hA hJ κmin hmin hκ hRow B r hB hr hBound hu

theorem rawTopOriginalPhysicalSignedFineScalarTaylor432(cut center:RawTopOrdinaryCoordinate432 N)(k:ℕ)(hk:k≤4):
    rawTopNormalizedTaylor432 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A) k=
      (∑h:RawTopOrdinarySignedChannel432,rawTopOriginalNativeFineCoefficient432 N steps row
         (rawTopOrdinarySignedPotential432 N cut center h A) k)/
       (Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by
  let A':=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h A
  have hB' (h:RawTopOrdinarySignedChannel432):∀l,‖rawTopPhysicalStoredMatrix432 (A' h) l‖≤B:=
    rawTopOriginalSignedStoredBound432 N A B hBound cut center h
  let f:=fun h:RawTopOrdinarySignedChannel432=>rawTopOriginalPhysicalFineScalar432 N steps row (A' h)
  have hf:∀h,AnalyticAt ℝ (f h) 0:=by
    intro h
    unfold f rawTopOriginalPhysicalFineScalar432
    exact Finset.analyticAt_fun_sum _ (fun x _=>Finset.analyticAt_fun_sum _ (fun p _=>
      rawTopActualOriginalFineFaceScalarAnalytic432 N J steps hA hJ κmin hmin hκ row hRow
        (A' h) B r hB hr (hB' h) hu x p))
  have hfs:AnalyticAt ℝ (fun w=>∑h:RawTopOrdinarySignedChannel432,f h w) 0:=
    Finset.analyticAt_fun_sum _ (fun h _=>hf h)
  change rawTopNormalizedTaylor432 (fun w=>(∑h,f h w)/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) k=_
  simp only [div_eq_inv_mul]
  rw [rawTopNormalizedTaylorScalar432 _ _ k hfs.contDiffAt,
      rawTopNormalizedTaylorSum432 f k (fun h=>(hf h).contDiffAt)]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  exact rawTopActualOriginalFineScalarTaylor432 N J steps hA hJ κmin hmin hκ row hRow
    (A' h) B r hB hr (hB' h) hu k hk

theorem rawTopNativeRadialSignedFineZero432(cut center:RawTopOrdinaryCoordinate432 N):
    rawTopNormalizedTaylor432 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A) 0=0:=by
  rw [rawTopOriginalPhysicalSignedFineScalarTaylor432
    N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu cut center 0 (by decide)]
  simp [rawTopOriginalNativeFineZeroCoefficient432]

theorem rawTopNativeRadialSignedFineLinear432(cut center:RawTopOrdinaryCoordinate432 N):
    rawTopNormalizedTaylor432 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A) 1=0:=by
  rw [rawTopOriginalPhysicalSignedFineScalarTaylor432
    N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu cut center 1 (by decide)]
  simp [rawTopOriginalNativeFineLinearCoefficient432]

theorem rawTopNativeRadialSignedFineQuadratic432(cut center:RawTopOrdinaryCoordinate432 N):
    iteratedFDeriv ℝ 2 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A) 0 (fun _=>1)/
      (Nat.factorial 2:ℝ)=rawTopOrdinaryFineP2_432 N steps row cut center A:=by
  rw [←rawTopNormalizedTaylorEq432,rawTopOriginalPhysicalSignedFineScalarTaylor432
      N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu cut center 2 (by decide)]
  unfold rawTopOrdinaryFineP2_432
  simp_rw [rawTopOriginalNativeFineQuadraticCoefficient432]

theorem rawTopOriginalPhysicalSignedFineScalarP3_432(cut center:RawTopOrdinaryCoordinate432 N):
    iteratedFDeriv ℝ 3 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A) 0 (fun _=>1)/
      (Nat.factorial 3:ℝ)=rawTopOrdinaryFineP3_432 N steps row cut center A:=by
  rw [←rawTopNormalizedTaylorEq432,rawTopOriginalPhysicalSignedFineScalarTaylor432
      N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu cut center 3 (by decide)]
  unfold rawTopOrdinaryFineP3_432
  simp_rw [rawTopOriginalNativeFineCubicCoefficient432]

theorem rawTopOriginalPhysicalSignedFineScalarP4_432(cut center:RawTopOrdinaryCoordinate432 N):
    iteratedFDeriv ℝ 4 (rawTopOriginalPhysicalSignedFineScalar432 N steps row cut center A) 0 (fun _=>1)/
      (Nat.factorial 4:ℝ)=rawTopOrdinaryFineP4_432 N steps row cut center A:=by
  rw [←rawTopNormalizedTaylorEq432,rawTopOriginalPhysicalSignedFineScalarTaylor432
      N J steps hA hJ κmin hmin hκ row hRow A B r hB hr hBound hu cut center 4 (by decide)]
  unfold rawTopOrdinaryFineP4_432
  simp_rw [rawTopOriginalNativeFineQuarticCoefficient432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalSignedStoredBound432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalPhysicalSignedFineScalarTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalPhysicalSignedFineScalarP3_432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalPhysicalSignedFineScalarP4_432
