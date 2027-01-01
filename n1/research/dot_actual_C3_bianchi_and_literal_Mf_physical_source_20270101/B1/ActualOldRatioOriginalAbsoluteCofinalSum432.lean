import ActualOldRatioOriginalQuadraticDegreeTail432

/-! Literal original linear coordinate mass and full positive
quadratic degree series of the actual one selected chart.
All positive ordered labels retained, no finite coefficient
cancellation before prices. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedWindowMean851 Matrix
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(src:G→ℝ)
variable (β:ℂ)(g:ℝ)(loc:I↪G)
local notation "E"=>A*actualSymCovariance A O-1
local notation "AA"=>actualOldRatioAbsMatrix432 A
local notation "EE"=>actualOldRatioAbsMatrix432 E
variable (e c:ℝ)(he:0≤e)(hc:0≤c)(he1:e<1)
variable (hEr:∀i,(∑j:G,EE i j)≤e)(hEc:∀j,(∑i:G,EE i j)≤e)
variable (hAr:∀i,(∑j:G,AA i j)≤c)(hAc:∀j,(∑i:G,AA i j)≤c)

def actualOldRatioOriginalLinearAbs432(z:I→ℝ):ℝ:=
  ∑i:I,‖ratioExponent A O src β g loc z (.linear i)‖

theorem actualOldRatioOriginalLinearAbsEq432(z:I→ℝ):
    actualOldRatioOriginalLinearAbs432 A O src β g loc z=
      ∑i:I,(‖β‖*|g|*|(A *ᵥ actualFullMean A O src+src) (loc i)|)*|z i|:=by
  unfold actualOldRatioOriginalLinearAbs432
  apply Finset.sum_congr rfl
  intro i _
  simp [ratioExponent,ratioCoefficient,ratioEndpoints,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem actualOldRatioOriginalQuadraticSummable432(z:I→ℝ):
    Summable (fun n:ℕ=>actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc n z):=by
  let K:ℝ:=(‖β‖*g^2/2)*c*e*(∑i:I,(z i)^2)
  have hK:0≤K:=by unfold K;positivity
  have hGeom:Summable(fun n:ℕ=>K*e^n):=
    (summable_geometric_of_lt_one he he1).mul_left K
  apply Summable.of_nonneg_of_le (fun n=>by unfold actualOldRatioOriginalQuadraticDegreeMass432;positivity) _ hGeom
  intro n
  exact (actualOldRatioOriginalQuadraticDegreeMassBound432 A O src β g loc e c he hc hEr hEc hAr hAc n z).trans_eq
    (by unfold K;rw [pow_succ];ring)

theorem actualOldRatioOriginalQuadraticTsumBound432(z:I→ℝ):
    (∑'n:ℕ,actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc n z)≤
      (‖β‖*g^2/2)*c*(e/(1-e))*(∑i:I,(z i)^2):=by
  let K:ℝ:=(‖β‖*g^2/2)*c*e*(∑i:I,(z i)^2)
  have hGeom:Summable(fun n:ℕ=>K*e^n):=
    (summable_geometric_of_lt_one he he1).mul_left K
  have hS:=actualOldRatioOriginalQuadraticSummable432 A O src β g loc e c he hc he1 hEr hEc hAr hAc z
  calc
    _≤∑' n:ℕ,K*e^n:=hS.tsum_le_tsum (fun n=>
      (actualOldRatioOriginalQuadraticDegreeMassBound432 A O src β g loc e c he hc hEr hEc hAr hAc n z).trans_eq
        (by unfold K;rw [pow_succ];ring)) hGeom
    _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one he he1];unfold K;ring

theorem actualOldRatioOriginalQuadraticTailTsumBound432(H:ℕ)(z:I→ℝ):
    (∑'n:ℕ,actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc (H+1+n) z)≤
      (‖β‖*g^2/2)*c*(e^(H+2)/(1-e))*(∑i:I,(z i)^2):=by
  let K:ℝ:=(‖β‖*g^2/2)*c*e^(H+2)*(∑i:I,(z i)^2)
  have hGeom:Summable(fun n:ℕ=>K*e^n):=
    (summable_geometric_of_lt_one he he1).mul_left K
  have hCap:∀n:ℕ,actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc (H+1+n) z≤K*e^n:=by
    intro n
    exact (actualOldRatioOriginalQuadraticDegreeMassBound432 A O src β g loc e c he hc hEr hEc hAr hAc (H+1+n) z).trans_eq
      (by unfold K; rw [show H+1+n+1=H+2+n by omega,pow_add];ring)
  have hS:Summable (fun n:ℕ=>actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc (H+1+n) z):=
    Summable.of_nonneg_of_le (fun n=>by unfold actualOldRatioOriginalQuadraticDegreeMass432;positivity) hCap hGeom
  exact (hS.tsum_le_tsum hCap hGeom).trans_eq
    (by rw [tsum_mul_left,tsum_geometric_of_lt_one he he1];unfold K;ring)

end
end Step17Source.Occupied.Marked
