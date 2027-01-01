import ActualOldRatioPositiveOrderedDegreeQuadratic432

/-! Direct original RatioLabel.quadratic coefficient/exponent
pre-sum at arbitrary ordered degree and positive finite tail.
The full actual E=A Csym−I, all intermediate labels and
literal standardized endpoint product are retained. Source-only. -/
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

def actualOldRatioQuadraticOrderedLabel432(n:ℕ)(i j:I)(f:Fin(n+1)→G):RatioLabel G I:=
  .quadratic i j (f 0) (List.ofFn fun k:Fin n=>f k.succ)

def actualOldRatioOriginalQuadraticDegreeMass432(n:ℕ)(z:I→ℝ):ℝ:=
  ∑i:I,∑j:I,∑f:Fin(n+1)→G,‖ratioExponent A O src β g loc z
    (actualOldRatioQuadraticOrderedLabel432 n i j f)‖

theorem actualOldRatioOriginalQuadraticDegreeMassEq432(n:ℕ)(z:I→ℝ):
    actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc n z=
      (‖β‖*g^2/2)*actualOldRatioAbsoluteOrderedDegree432 A E loc (n+1) z:=by
  unfold actualOldRatioOriginalQuadraticDegreeMass432 actualOldRatioAbsoluteOrderedDegree432
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro f _
  simp [ratioExponent,ratioCoefficient,actualOldRatioQuadraticOrderedLabel432,
    ratioEndpoints,List.ofFn_succ,norm_mul,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,sq_abs] <;> ring

theorem actualOldRatioOriginalQuadraticDegreeMassBound432(n:ℕ)(z:I→ℝ):
    actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc n z≤
      (‖β‖*g^2/2)*c*e^(n+1)*(∑i:I,(z i)^2):=by
  rw [actualOldRatioOriginalQuadraticDegreeMassEq432]
  exact (mul_le_mul_of_nonneg_left
    (actualOldRatioAbsoluteOrderedDegreeBound432 A E loc e c he hc hEr hEc hAr hAc (n+1) z)
    (by positivity)).trans_eq (by ring)

/-- Actual degree n indexes REST-list length. At H retained
all n≤H, omitted finite tail begins n=H+1, hence n+1≥H+2. -/
theorem actualOldRatioOriginalQuadraticFiniteTailBound432(H K:ℕ)(z:I→ℝ):
    (∑n∈Finset.range K,actualOldRatioOriginalQuadraticDegreeMass432 A O src β g loc (H+1+n) z)≤
      (‖β‖*g^2/2)*c*(e^(H+2)/(1-e))*(∑i:I,(z i)^2):=by
  have hcoef:0≤(‖β‖*g^2/2)*c*e^(H+2)*(∑i:I,(z i)^2):=by positivity
  calc
    _≤∑n∈Finset.range K,(‖β‖*g^2/2)*c*e^(H+1+n+1)*(∑i:I,(z i)^2):=
      Finset.sum_le_sum fun n _=>actualOldRatioOriginalQuadraticDegreeMassBound432
        A O src β g loc e c he hc hEr hEc hAr hAc (H+1+n) z
    _=((‖β‖*g^2/2)*c*e^(H+2)*(∑i:I,(z i)^2))*(∑n∈Finset.range K,e^n):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [show H+1+n+1=H+2+n by omega,pow_add]
      ring
    _≤_=by
      have hsum:(∑n∈Finset.range K,e^n)≤(1-e)⁻¹:=by
        have hh:=sum_geometric_lt_of_lt_one K he he1
        linarith
      exact (mul_le_mul_of_nonneg_left hsum hcoef).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
