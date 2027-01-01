import ActualOldHistoryCurrentColumnPhysicalIncidence432
import ActualOldHistoryPhysicalAPColorPrice432

/-! Actual original current variable box normalization:
fine row 24 L^{4k} true incidence paths, coarse column
24 L^{4(k+1)}; each same physical coefficient weight
L sqrt L/(24 L^{4(k+1)}), so ratio L^-5/2 vs L^3/2.
One genuine complete ordered route length weight. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}(L k:ℕ)(hL:0<L)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a)
local notation "Choice"=>ActualFirstVariablePathChoice L (k+1)
local notation "S"=>actualFirstVariableSmoothColorColumnBank (M:=M) L (k+1) U cut r stride a

def actualOldCurrentColumnCommonPrice432:ℝ:=
  ((L:ℝ)*Real.sqrt L/((L:ℝ)^(4*(k+1))*24))*Real.exp(a*stride*(2*(k+1)*L))

theorem actualOldCurrentColumnScalarNorm432:
    ‖actualFirstVariableColumnScalar L (k+1)‖=
      (L:ℝ)*Real.sqrt L/((L:ℝ)^(4*(k+1))*24):=by
  unfold actualFirstVariableColumnScalar
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real]
  rw [abs_of_nonneg (by positivity)]

theorem actualOldCurrentColumnCommonPriceNonneg432:0≤actualOldCurrentColumnCommonPrice432 L k stride a:=by
  unfold actualOldCurrentColumnCommonPrice432
  positivity

theorem actualOldCurrentColumnWeightedPathPrice432(x:SpinSite N)(y:SpinSite M)(p:Choice)(c d:Fin 3):
    ‖(S).coeff x y p c d‖*(S).weight x y p≤
      if actualOldCurrentColumnEndpointMatch432 L k x y p then
        actualOldCurrentColumnCommonPrice432 L k stride a else 0:=by
  unfold actualOldCurrentColumnEndpointMatch432
  by_cases h:actualOccupiedPaperRouteEnd x.1 (actualFirstVariableRoute L (k+1) p)=
      actualSmoothRoot L y.1 ∧x.2=y.2
  · simp only [actualFirstVariableSmoothColorColumnBank,h,if_true,Matrix.smul_apply,smul_eq_mul,norm_mul]
    rw [actualOldHistoryPaperAPNorm432,mul_one,actualOldCurrentColumnScalarNorm432]
    unfold actualOldCurrentColumnCommonPrice432
    apply mul_le_mul
    · exact mul_le_of_le_one_right (by positivity)
        (actualOldHistoryPaperTransportEntryNorm432 U x.1 _ c d)
    · apply Real.exp_le_exp.mpr
      have hh:=actualOldColumnOffsetLengthBound432 L (k+1) p
      have hs0:0≤a*(stride:ℝ):=by positivity
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hs0
    · positivity
    · positivity
  · simp [actualFirstVariableSmoothColorColumnBank,h]

/-- Exact cancellation of the original ordered path divisor,
no extra factor for the 24 orders or spin-diagonal source. -/
theorem actualOldCurrentColumnFineRowPrice432(hNM:N.val=L*M.val)(x:SpinSite N)(c d:Fin 3):
    (∑p:SpinSite M×Choice,‖(S).coeff x p.1 p.2 c d‖*(S).weight x p.1 p.2)≤
      ((L:ℝ)*Real.sqrt L/(L:ℝ)^4)*Real.exp(a*stride*(2*(k+1)*L)):=by
  classical
  have h0:0≤actualOldCurrentColumnCommonPrice432 L k stride a:=actualOldCurrentColumnCommonPriceNonneg432 L k stride a
  calc
    _≤∑p:SpinSite M×Choice,if actualOldCurrentColumnEndpointMatch432 L k x p.1 p.2 then
        actualOldCurrentColumnCommonPrice432 L k stride a else 0:=
      Finset.sum_le_sum(fun p _=>actualOldCurrentColumnWeightedPathPrice432 L k hL U cut r stride a ha x p.1 p.2 c d)
    _=(((Finset.univ:Finset (SpinSite M×Choice)).filter
        (fun p=>actualOldCurrentColumnEndpointMatch432 L k x p.1 p.2)).card:ℝ)*
        actualOldCurrentColumnCommonPrice432 L k stride a:=by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _≤(24*(L:ℝ)^(4*k))*actualOldCurrentColumnCommonPrice432 L k stride a:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldCurrentColumnFineRowCard432 L k hL hNM x) h0
    _=_:=by
      unfold actualOldCurrentColumnCommonPrice432
      rw [show 4*(k+1)=4*k+4 by ring,pow_add]
      field_simp [show (L:ℝ)≠0 by exact_mod_cast Nat.ne_of_gt hL]
      <;> ring

theorem actualOldCurrentColumnCoarseColumnPrice432(hNM:N.val=L*M.val)(y:SpinSite M)(c d:Fin 3):
    (∑p:SpinSite N×Choice,‖(S).coeff p.1 y p.2 c d‖*(S).weight p.1 y p.2)≤
      ((L:ℝ)*Real.sqrt L)*Real.exp(a*stride*(2*(k+1)*L)):=by
  classical
  have h0:0≤actualOldCurrentColumnCommonPrice432 L k stride a:=actualOldCurrentColumnCommonPriceNonneg432 L k stride a
  calc
    _≤∑p:SpinSite N×Choice,if actualOldCurrentColumnEndpointMatch432 L k p.1 y p.2 then
        actualOldCurrentColumnCommonPrice432 L k stride a else 0:=
      Finset.sum_le_sum(fun p _=>actualOldCurrentColumnWeightedPathPrice432 L k hL U cut r stride a ha p.1 y p.2 c d)
    _=(((Finset.univ:Finset (SpinSite N×Choice)).filter
        (fun p=>actualOldCurrentColumnEndpointMatch432 L k p.1 y p.2)).card:ℝ)*
        actualOldCurrentColumnCommonPrice432 L k stride a:=by rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _≤(24*(L:ℝ)^(4*(k+1)))*actualOldCurrentColumnCommonPrice432 L k stride a:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldCurrentColumnCoarseColumnCard432 L k hL hNM y) h0
    _=_:=by
      unfold actualOldCurrentColumnCommonPrice432
      field_simp [show (L:ℝ)≠0 by exact_mod_cast Nat.ne_of_gt hL]
      <;> ring
end
end Step17Source.Occupied.Marked
