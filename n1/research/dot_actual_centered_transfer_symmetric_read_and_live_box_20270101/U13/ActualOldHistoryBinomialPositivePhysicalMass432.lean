import ActualOldCountablePhysicalPathPositivePowerSeries432
import Mathlib.Data.Nat.Choose.Central

/-! Actual original binomial cap correction: positive complete
geometric series on the native physical power labels. No
pre-summed signed operator norm. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal Matrix
noncomputable section
namespace ActualCountableColorPath
variable {I J Read:Type}
theorem positiveEntryMass_add (A B:ActualCountableColorPath I J Read)(i:I)(j:J)(c d:Fin 3):
    (A.add B).positiveEntryMass i j c d=
      A.positiveEntryMass i j c d+B.positiveEntryMass i j c d:=by
  unfold positiveEntryMass
  change (∑'p:A.Path i j⊕B.Path i j,_) = _
  rw [ENNReal.tsum_sum]
  rfl
theorem positiveRowMass_add (A B:ActualCountableColorPath I J Read)(i:I)(c:Fin 3):
    (A.add B).positiveRowMass i c=A.positiveRowMass i c+B.positiveRowMass i c:=by
  simp only [positiveRowMass,positiveEntryMass_add,ENNReal.tsum_add]
theorem positiveColumnMass_add (A B:ActualCountableColorPath I J Read)(j:J)(d:Fin 3):
    (A.add B).positiveColumnMass j d=A.positiveColumnMass j d+B.positiveColumnMass j d:=by
  simp only [positiveColumnMass,positiveEntryMass_add,ENNReal.tsum_add]
theorem positiveEntryMass_scale (A:ActualCountableColorPath I J Read)(a:ℂ)(i:I)(j:J)(c d:Fin 3):
    (A.scale a).positiveEntryMass i j c d=ENNReal.ofReal ‖a‖*A.positiveEntryMass i j c d:=by
  unfold positiveEntryMass
  rw [ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [pricedEntry,scale,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  rw [ENNReal.ofReal_mul (norm_nonneg _)]
theorem positiveRowMass_scale (A:ActualCountableColorPath I J Read)(a:ℂ)(i:I)(c:Fin 3):
    (A.scale a).positiveRowMass i c=ENNReal.ofReal ‖a‖*A.positiveRowMass i c:=by
  simp only [positiveRowMass,positiveEntryMass_scale,ENNReal.tsum_mul_left]
theorem positiveColumnMass_scale (A:ActualCountableColorPath I J Read)(a:ℂ)(j:J)(d:Fin 3):
    (A.scale a).positiveColumnMass j d=ENNReal.ofReal ‖a‖*A.positiveColumnMass j d:=by
  simp only [positiveColumnMass,positiveEntryMass_scale,ENNReal.tsum_mul_left]
end ActualCountableColorPath

theorem actualOldHistoryBinomialNorm432(n:ℕ):‖actualBandBinomialCoefficient n‖≤1:=by
  unfold actualBandBinomialCoefficient
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_natCast,Complex.norm_ofNat]
  apply (div_le_one (by positivity)).2
  exact_mod_cast Nat.centralBinom_le_four_pow n

theorem actualOldHistoryBinomialPowerRow432
    {I Read:Type}[Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (b:ℝ≥0∞)(hE:∀i c,E.positiveRowMass i c≤b)(i:I)(c:Fin 3):
    (ActualCountableColorPath.series actualBandBinomialCoefficient (E.pow)).positiveRowMass i c≤
      (1-b)⁻¹:=by
  apply (ActualCountableColorPath.positiveRowMass_series_le E.pow actualBandBinomialCoefficient
    actualOldHistoryBinomialNorm432 i c).trans
  rw [←ENNReal.tsum_geometric]
  exact ENNReal.tsum_le_tsum(fun n=>ActualCountableColorPath.positiveRowMass_pow_le E b hE n i c)

theorem actualOldHistoryBinomialPowerColumn432
    {I Read:Type}[Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (b:ℝ≥0∞)(hE:∀i c,E.positiveColumnMass i c≤b)(j:I)(d:Fin 3):
    (ActualCountableColorPath.series actualBandBinomialCoefficient (E.pow)).positiveColumnMass j d≤
      (1-b)⁻¹:=by
  apply (ActualCountableColorPath.positiveColumnMass_series_le E.pow actualBandBinomialCoefficient
    actualOldHistoryBinomialNorm432 j d).trans
  rw [←ENNReal.tsum_geometric]
  exact ENNReal.tsum_le_tsum(fun n=>ActualCountableColorPath.positiveColumnMass_pow_le E b hE n j d)

end
end Step17Source.Occupied.Marked
