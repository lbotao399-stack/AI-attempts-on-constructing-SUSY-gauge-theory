import ActualOldNativeRatioMayerEndpointBound432
/-! Actual original finite set of label Mayer factors with every true
endpoint occurrence counted. No independence and no bound on z.
The same Gaussian's diagonal hit vector is the exact sum of the
original b=sqrt|a| coefficient prices, preserving repeats. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
def actualOldNativeRatioEndpointHit432(F:Finset (RatioLabel G I))(b:RatioLabel G I→ℝ)(i:I):ℝ:=
    ∑l∈F,b l*((ratioEndpoints l).count i:ℝ)
theorem actualOldNativeRatioEndpointHitNonneg432(F:Finset (RatioLabel G I))(b:RatioLabel G I→ℝ)
    (hb:∀l∈F,0≤b l)(i:I):0≤actualOldNativeRatioEndpointHit432 F b i:=
  Finset.sum_nonneg fun l hl=>mul_nonneg (hb l hl) (by positivity)

theorem actualOldNativeRatioEndpointFullSum432(z:I→ℝ)(l:RatioLabel G I):
    (∑i∈(ratioEndpoints l).toFinset,((ratioEndpoints l).count i:ℝ)*(z i)^2)=
      ∑i:I,((ratioEndpoints l).count i:ℝ)*(z i)^2:=by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hnot:i∉ratioEndpoints l:=by simpa using hi
  simp [List.count_eq_zero_of_not_mem hnot]

theorem actualOldNativeRatioMayerFiniteHit432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(F:Finset (RatioLabel G I))
    (h:∀l∈F,ratioPrice A O j β g loc l≤1):
    let b:=ratioPrice A O j β g loc
    let d:=actualOldNativeRatioEndpointHit432 F b
    ‖∏l∈F,(Complex.exp (ratioExponent A O j β g loc z l)-1)‖≤
      (∏l∈F,2*b l)*Real.exp ((∑l∈F,b l)+(∑i:I,d i*(z i)^2)):=by
  intro b d
  have h0:∀l∈F,0≤b l:=fun _ _=>Real.sqrt_nonneg _
  rw [norm_prod]
  calc
    _≤∏l∈F,(2*b l*Real.exp (b l*(1+∑i:I,((ratioEndpoints l).count i:ℝ)*(z i)^2))):=by
      apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
      intro l hl
      have hh:=actualOldNativeRatioMayerEndpointBound432 A O j β g loc z l (h l hl)
      rw [actualOldNativeRatioEndpointFullSum432] at hh
      exact hh
    _=(∏l∈F,2*b l)*Real.exp (∑l∈F,b l*(1+∑i:I,((ratioEndpoints l).count i:ℝ)*(z i)^2)):=by
      rw [Finset.prod_mul_distrib,←Real.exp_sum]
    _=_:=by
      congr 2
      simp_rw [mul_add,mul_one,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      unfold d actualOldNativeRatioEndpointHit432
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioEndpointHitNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMayerFiniteHit432
