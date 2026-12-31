import ActualOldHistoryFourierPhysicalScalarReentry432
import ActualOldHistoryCurrentColumnRouteLift432
import ActualOldHistoryBandCompleteRowPrice432

/-! Actual literal primitive T and capped two-route E scalar
geometric budget at the physical stride. Two routes compare
same lifted endpoint, true joined length is |z|+|w| and
canonical comparison length ≤ same. Explicit polynomial
spare, no offcap weak field claim. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal Matrix
noncomputable section

theorem actualOldBandJoinedLength432(p:ActualOccupiedTwoBandPaths):
    (actualBandJoinedRoute p).length=
      actualOldLiftNormOne432 p.1.1+actualOldLiftNormOne432 p.2.1:=by
  simp [actualBandJoinedRoute,actualOldOrderedRouteLength432,actualOldLiftNormOne432]

theorem actualOldBandComparisonLength432(p:ActualOccupiedTwoBandPaths):
    (actualBandComparisonRoute p).length≤
      actualOldLiftNormOne432 p.1.1+actualOldLiftNormOne432 p.2.1:=by
  rw [actualBandComparisonRoute,canonicalRoute_length,actualOldLiftNormOne432,
    actualOldLiftNormOne432,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _=>Int.natAbs_add_le _ _)

def actualOldHistoryLiftExpMass432(δ:ℝ):ℝ:=((1+Real.exp(-δ))/(1-Real.exp(-δ)))^4
def actualOldHistoryBandPolySpare432(δ:ℝ):ℝ:=max 1 (2/δ)

/-- Polynomial factor of the genuine joined/canonical route
difference spends only a fixed fraction of the strip. -/
theorem actualOldHistoryBandPolyExpBound432(δ x:ℝ)(hδ:0<δ)(hx:0≤x):
    (1+x)^2≤(actualOldHistoryBandPolySpare432 δ)^2*Real.exp(δ*x):=by
  let M:=actualOldHistoryBandPolySpare432 δ
  have hM:1≤M:=le_max_left _ _
  have hm:2/δ≤M:=le_max_right _ _
  have hd:1≤M*(δ/2):=by
    have hh:=mul_le_mul_of_nonneg_right hm (show 0≤δ/2 by positivity)
    have he:2/δ*(δ/2)=1:=by field_simp
    exact he ▸ hh
  have h1:1+x≤M*(1+(δ/2)*x):=by
    have hh:=mul_le_mul_of_nonneg_right hd hx
    nlinarith
  have hExp:1+(δ/2)*x≤Real.exp((δ/2)*x):=by
    simpa [add_comm] using Real.add_one_le_exp ((δ/2)*x)
  have h2:1+x≤M*Real.exp((δ/2)*x):=
    h1.trans (mul_le_mul_of_nonneg_left hExp (by linarith))
  have h3:=pow_le_pow_left₀ (show 0≤1+x by linarith) h2 2
  rw [mul_pow,←Real.exp_nat_mul] at h3
  convert h3 using 1 <;> ring

def actualOldHistoryTransportStripPathPrice432(C σ w:ℝ)(p:ActualOccupiedFourierPath):ℝ:=
  (4*C/24)*Real.exp (-(σ-w)*(actualOldLiftNormOne432 p.1:ℝ))

theorem actualOldHistoryTransportScalarStripEq432(C σ a:ℝ)(stride:ℕ)(p:ActualOccupiedFourierPath):
    actualOldHistoryTransportScalarPathPrice432 stride a (actualOldHistoryStripProfile432 C σ) p=
      actualOldHistoryTransportStripPathPrice432 C σ (a*stride) p:=by
  unfold actualOldHistoryTransportScalarPathPrice432 actualOldHistoryTransportStripPathPrice432
    actualOldHistoryStripProfile432
  rw [actualOldOrderedRouteLength432,←actualOldLiftNormOne432]
  rw [show 4*(C*Real.exp(-σ*(actualOldLiftNormOne432 p.1:ℝ))/24)*
      Real.exp(a*stride*(actualOldLiftNormOne432 p.1:ℝ))=
      (4*C/24)*(Real.exp(-σ*(actualOldLiftNormOne432 p.1:ℝ))*
      Real.exp(a*stride*(actualOldLiftNormOne432 p.1:ℝ))) by ring,←Real.exp_add]
  congr 2
  ring

def actualOldHistoryErrorStripPathPrice432(C ε K η:ℝ)(p:ActualOccupiedTwoBandPaths×Fin 4):ℝ:=
  (8*C^2*K*η*(actualOldHistoryBandPolySpare432 ε)^2/(24:ℝ)^2)*
    Real.exp(-ε*(actualOldLiftNormOne432 p.1.1.1:ℝ))*
    Real.exp(-ε*(actualOldLiftNormOne432 p.1.2.1:ℝ))

theorem actualOldHistoryErrorScalarStripBound432(C σ a K η:ℝ)(stride:ℕ)
    (hC:0≤C)(ha:0≤a)(hK:0≤K)(hη:0≤η)
    (hε:0<(σ-2*a*stride)/2)(p:ActualOccupiedTwoBandPaths×Fin 4):
    actualOldHistoryErrorScalarPathPrice432 stride a η K (actualOldHistoryStripProfile432 C σ) p≤
      actualOldHistoryErrorStripPathPrice432 C ((σ-2*a*stride)/2) K η p:=by
  let ε:ℝ:=(σ-2*a*stride)/2
  let x:ℝ:=actualOldLiftNormOne432 p.1.1.1
  let y:ℝ:=actualOldLiftNormOne432 p.1.2.1
  have hJ:((actualBandJoinedRoute p.1).length:ℝ)=x+y:=by exact_mod_cast actualOldBandJoinedLength432 p.1
  have hC0:((actualBandComparisonRoute p.1).length:ℝ)≤x+y:=by exact_mod_cast actualOldBandComparisonLength432 p.1
  have hW:Real.exp (a*stride*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length))≤
      Real.exp (2*a*stride*(x+y)):=by
    apply Real.exp_le_exp.mpr
    push_cast
    rw [hJ]
    nlinarith [mul_le_mul_of_nonneg_left hC0 (show 0≤a*stride by positivity)]
  have hp:=actualOldHistoryBandPolyExpBound432 ε (x+y) hε (by unfold x y;positivity)
  unfold actualOldHistoryErrorScalarPathPrice432 actualOldHistoryStripProfile432
    actualOldHistoryErrorStripPathPrice432
  rw [hJ]
  calc
    _≤4*(C*Real.exp(-σ*x)*(C*Real.exp(-σ*y))/(24:ℝ)^2*
      (2*K*η*(actualOldHistoryBandPolySpare432 ε)^2*Real.exp(ε*(x+y))))*
      Real.exp(2*a*stride*(x+y)):=by
      apply mul_le_mul
      · gcongr
        exact hp
      · exact hW
      · positivity
      · positivity
    _=(8*C^2*K*η*(actualOldHistoryBandPolySpare432 ε)^2/(24:ℝ)^2)*
        (Real.exp(-σ*x)*Real.exp(-σ*y)*Real.exp(ε*(x+y))*Real.exp(2*a*stride*(x+y))):=by ring
    _=_:=by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
      rw [show -σ*x + -σ*y + ε*(x+y) + 2*a*stride*(x+y)=(-ε*x)+(-ε*y) by unfold ε;ring]
      rw [Real.exp_add]
      ring

end
end Step17Source.Occupied.Marked
