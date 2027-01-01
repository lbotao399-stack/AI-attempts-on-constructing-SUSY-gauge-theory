import ActualOldRatioPositiveOrderedChainRowCol432

/-! Exact actual full absolute exponent pre-sum at one true
ordered chain degree, retaining all interior labels and
possibly repeated endpoints. The original beta*g^2/2
is applied once, and the bound uses one actual coordinate
square sum, not number of labels or physical volume.
Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable (A E:Matrix G G ℝ)(loc:I↪G)
variable (e c:ℝ)(he:0≤e)(hc:0≤c)
local notation "AA"=>actualOldRatioAbsMatrix432 A
local notation "EE"=>actualOldRatioAbsMatrix432 E
variable (hEr:∀i,(∑j:G,EE i j)≤e)(hEc:∀j,(∑i:G,EE i j)≤e)
variable (hAr:∀i,(∑j:G,AA i j)≤c)(hAc:∀j,(∑i:G,AA i j)≤c)

def actualOldRatioAbsoluteOrderedDegree432(n:ℕ)(z:I→ℝ):ℝ:=
  ∑i:I,∑j:I,∑f:Fin n→G,
    |actualRatioChain A E (loc i) (loc j) (List.ofFn f)|*|z i*z j|

theorem actualOldRatioAbsoluteOrderedDegreeBound432(n:ℕ)(z:I→ℝ):
    actualOldRatioAbsoluteOrderedDegree432 A E loc n z≤e^n*c*(∑i:I,(z i)^2):=by
  let P:=EE^n*AA
  have hp:∀i j,0≤P i j:=actualOldRatioPositiveOrderedMatrixNonneg432 A E n
  have hr:∀i:I,(∑j:I,P (loc i) (loc j))≤e^n*c:=by
    intro i
    simpa [P,actualOldRatioOriginalAbsoluteFullDegree432] using
      actualOldRatioPositiveOrderedEndpointRow432 A E e c he hc hEr hAr loc n i
  have hco:∀j:I,(∑i:I,P (loc i) (loc j))≤e^n*c:=by
    intro j
    simpa [P,actualOldRatioOriginalAbsoluteFullDegree432] using
      actualOldRatioPositiveOrderedEndpointColumn432 A E e c he hc hEc hAc loc n j
  unfold actualOldRatioAbsoluteOrderedDegree432
  simp_rw [←Finset.sum_mul,actualOldRatioOriginalAbsoluteFullDegree432]
  change (∑i:I,∑j:I,P (loc i) (loc j)*|z i*z j|)≤_
  calc
    _≤∑i:I,∑j:I,P (loc i) (loc j)*((z i)^2+(z j)^2)/2:=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      have hz:|z i*z j|≤((z i)^2+(z j)^2)/2:=by
        rw [abs_mul]
        nlinarith [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j)]
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hz (hp (loc i) (loc j))
    _=((∑i:I,(∑j:I,P (loc i) (loc j))*(z i)^2)+
      (∑j:I,(∑i:I,P (loc i) (loc j))*(z j)^2))/2:=by
      simp only [mul_add,Finset.sum_div,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s:=(Finset.univ:Finset I)) (t:=Finset.univ)]
      simp_rw [←Finset.sum_mul]
      ring
    _≤_=by
      have h1:∀i:I,(∑j:I,P (loc i) (loc j))*(z i)^2≤e^n*c*(z i)^2:=
        fun i=>mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
      have h2:∀j:I,(∑i:I,P (loc i) (loc j))*(z j)^2≤e^n*c*(z j)^2:=
        fun j=>mul_le_mul_of_nonneg_right (hco j) (sq_nonneg _)
      exact (div_le_div_of_nonneg_right
        (add_le_add (Finset.sum_le_sum fun i _=>h1 i) (Finset.sum_le_sum fun j _=>h2 j))
        (by norm_num)).trans_eq (by rw [←Finset.mul_sum];ring)

end
end Step17Source.Occupied.Marked
