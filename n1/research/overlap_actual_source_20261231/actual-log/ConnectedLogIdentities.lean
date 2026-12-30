import NilpotentLog
import FiniteCoefficientLimits

/-! Literal nilpotent log/exp inverse and logarithm of even unit products.
No logarithm is taken of an auxiliary source with nonunit constant term. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Log
open Step17Prep.Subset Step17Prep.Exponent Filter
open scoped Topology BigOperators
variable {L I : Type} {l : Filter I}

theorem exp_unit_even (grade : L → Bool) (D : Coeff L) (d0 : D []=0)
    (hd : EvenCoeff grade D) : UnitEven grade (actualExp grade D) :=
  ⟨actualExp_unit grade D,actualExp_even grade D d0 hd⟩

theorem conv_unit_even (grade : L → Bool) (A B : Coeff L) (hA : UnitEven grade A)
    (hB : UnitEven grade B) : UnitEven grade (conv grade A B) := by
  refine ⟨?_,conv_even grade A B hA.2 hB.2⟩
  simp [conv,correctedValue,splits,hA.1,hB.1]

/-- The other inverse log(exp D)=D from the literal head-log formula and the
proved head equation of the actual factorial exponential. -/
theorem log_exp (grade : L → Bool) (D : Coeff L) (d0 : D []=0)
    (hd : EvenCoeff grade D) : actualLog grade (actualExp grade D) = D := by
  let Z := actualExp grade D
  have hZ : UnitEven grade Z := exp_unit_even grade D d0 hd
  have ha := (anchor_iff grade D Z).mp (actualExp_anchor grade D d0 hd)
  funext w
  cases w with
  | nil => exact (actualLog_zero grade Z).trans d0.symm
  | cons a w =>
    change head a (actualLog grade Z) w = head a D w
    rw [head_actualLog grade Z hZ a,ha.2 a,conv_assoc,conv_actualInv grade Z hZ.1,conv_one_right]

/-- Log of the product of two even normalized scalar coefficient families.
Uses the literal finite logarithm and actual factorial exponential addition
rather than a presumed formal logarithm operation. -/
theorem log_conv (grade : L → Bool) (A B : Coeff L)
    (hA : UnitEven grade A) (hB : UnitEven grade B) :
    actualLog grade (conv grade A B) = actualLog grade A + actualLog grade B := by
  let C := actualLog grade A
  let D := actualLog grade B
  have c0 : C []=0 := actualLog_zero grade A
  have d0 : D []=0 := actualLog_zero grade B
  have hc := actualLog_even grade A hA.2
  have hd := actualLog_even grade B hB.2
  have he : actualExp grade (C+D) = conv grade A B := by
    rw [actualExp_add grade C D c0 d0 hc hd]
    change conv grade (actualExp grade (actualLog grade A)) (actualExp grade (actualLog grade B)) = _
    rw [exp_log grade A hA,exp_log grade B hB]
  rw [← he,log_exp grade (C+D) (by simp [c0,d0]) (even_add grade C D hc hd)]

/-- In coefficient form of Z=e^{-C} Zns, K=log Z is exactly log Zns−C. -/
theorem connected_subtracted (grade : L → Bool) (C Zns : Coeff L)
    (c0 : C []=0) (ce : EvenCoeff grade C) (hns : UnitEven grade Zns) :
    actualLog grade (conv grade (actualExp grade (-C)) Zns) = actualLog grade Zns-C := by
  have hne : EvenCoeff grade (-C) := even_neg grade C ce
  have hn0 : (-C) []=0 := by simp [c0]
  rw [log_conv grade _ _ (exp_unit_even grade _ hn0 hne) hns,
    log_exp grade (-C) hn0 hne]
  abel

/-- The finite connected scalar shift identity if nonscalar source is unchanged
on the shifted profiles. No regularity/convergence of either C is used. -/
theorem connected_shift_difference (grade : L → Bool) (C Ct Zns : Coeff L)
    (c0 : C []=0) (ct0 : Ct []=0) (ce : EvenCoeff grade C) (cte : EvenCoeff grade Ct)
    (hns : UnitEven grade Zns) :
    actualLog grade (conv grade (actualExp grade (-Ct)) Zns) -
      actualLog grade (conv grade (actualExp grade (-C)) Zns) = C-Ct := by
  rw [connected_subtracted grade Ct Zns ct0 cte hns,connected_subtracted grade C Zns c0 ce hns]
  abel

/-- The already-subtracted connected coefficients converge whenever the
corresponding already-subtracted Z coefficients converge. This is a finite
polynomial receiver at each fixed word, with no separate C limit. -/
theorem actualLog_tendsto (grade : L → Bool) (Z : Coeff L) (Zn : I → Coeff L)
    (hZ : ∀ w,Tendsto (fun i => Zn i w) l (𝓝 (Z w))) (w : List L) :
    Tendsto (fun i => actualLog grade (Zn i) w) l (𝓝 (actualLog grade Z w)) := by
  have ha : ∀ w,Tendsto (fun i => aug (Zn i) w) l (𝓝 (aug Z w)) := by
    intro t
    exact (hZ t).sub tendsto_const_nhds
  unfold actualLog
  simp_rw [truncLog_apply]
  apply tendsto_finsetSum
  intro n hn
  exact (power_tendsto grade _ _ ha (n+1) w).const_mul _

#print axioms log_exp
#print axioms log_conv
#print axioms connected_subtracted
#print axioms connected_shift_difference
#print axioms actualLog_tendsto
end Step17Prep.Log
