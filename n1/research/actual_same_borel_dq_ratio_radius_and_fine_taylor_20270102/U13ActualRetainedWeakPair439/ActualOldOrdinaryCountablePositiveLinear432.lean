import ActualOldOrdinaryCountablePositiveShape432
/-! Literal countable disjoint addition, scalar and adjoint mass.
No signed cancellation or replacement path family. -/
noncomputable section
namespace Step17Source.Occupied.Marked
namespace ActualCountableColorPath
open scoped ENNReal Matrix BigOperators
variable {I J Read:Type}
theorem positiveEntryMass_add (A B:ActualCountableColorPath I J Read)(i:I)(j:J)(c d:Fin 3):
    (A.add B).positiveEntryMass i j c d=A.positiveEntryMass i j c d+B.positiveEntryMass i j c d:=by
  unfold positiveEntryMass
  exact ENNReal.summable.tsum_sum ENNReal.summable

theorem positiveRowMass_add (A B:ActualCountableColorPath I J Read)(i:I)(c:Fin 3):
    (A.add B).positiveRowMass i c=A.positiveRowMass i c+B.positiveRowMass i c:=by
  simp only [positiveRowMass,positiveEntryMass_add,ENNReal.tsum_add]
theorem positiveColumnMass_add (A B:ActualCountableColorPath I J Read)(j:J)(d:Fin 3):
    (A.add B).positiveColumnMass j d=A.positiveColumnMass j d+B.positiveColumnMass j d:=by
  simp only [positiveColumnMass,positiveEntryMass_add,ENNReal.tsum_add]
theorem positiveEntryMass_scale (A:ActualCountableColorPath I J Read)(b:ℂ)(i:I)(j:J)(c d:Fin 3):
    (A.scale b).positiveEntryMass i j c d=ENNReal.ofReal ‖b‖*A.positiveEntryMass i j c d:=by
  unfold positiveEntryMass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  unfold pricedEntry
  simp only [scale,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_assoc,ENNReal.ofReal_mul (norm_nonneg b)]
theorem positiveRowMass_scale (A:ActualCountableColorPath I J Read)(b:ℂ)(i:I)(c:Fin 3):
    (A.scale b).positiveRowMass i c=ENNReal.ofReal ‖b‖*A.positiveRowMass i c:=by
  simp only [positiveRowMass,positiveEntryMass_scale,ENNReal.tsum_mul_left]
theorem positiveColumnMass_scale (A:ActualCountableColorPath I J Read)(b:ℂ)(j:J)(d:Fin 3):
    (A.scale b).positiveColumnMass j d=ENNReal.ofReal ‖b‖*A.positiveColumnMass j d:=by
  simp only [positiveColumnMass,positiveEntryMass_scale,ENNReal.tsum_mul_left]
theorem positiveEntryMass_adj (A:ActualCountableColorPath I J Read)(i:I)(j:J)(c d:Fin 3):
    A.adj.positiveEntryMass j i d c=A.positiveEntryMass i j c d:=by
  simp only [positiveEntryMass,pricedEntry,adj,Matrix.conjTranspose_apply,norm_star]
theorem positiveRowMass_adj (A:ActualCountableColorPath I J Read)(j:J)(d:Fin 3):
    A.adj.positiveRowMass j d=A.positiveColumnMass j d:=by
  simp only [positiveRowMass,positiveColumnMass,positiveEntryMass_adj]
theorem positiveColumnMass_adj (A:ActualCountableColorPath I J Read)(i:I)(c:Fin 3):
    A.adj.positiveColumnMass i c=A.positiveRowMass i c:=by
  simp only [positiveRowMass,positiveColumnMass,positiveEntryMass_adj]

theorem positiveRowMass_powerSeries_half [Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (a:ℕ→ℂ)(ha:∀k,‖a k‖≤1)(hE:∀i c,E.positiveRowMass i c≤(2:ℝ≥0∞)⁻¹)(i:I)(c:Fin 3):
    (series a (pow E)).positiveRowMass i c≤2:=by
  exact (positiveRowMass_series_le (pow E) a ha i c).trans
    ((ENNReal.tsum_le_tsum (fun k=>positiveRowMass_pow_le E 2⁻¹ hE k i c)).trans_eq ENNReal.tsum_geometric_two)
theorem positiveColumnMass_powerSeries_half [Fintype I][DecidableEq I](E:ActualCountableColorPath I I Read)
    (a:ℕ→ℂ)(ha:∀k,‖a k‖≤1)(hE:∀i c,E.positiveColumnMass i c≤(2:ℝ≥0∞)⁻¹)(i:I)(c:Fin 3):
    (series a (pow E)).positiveColumnMass i c≤2:=by
  exact (positiveColumnMass_series_le (pow E) a ha i c).trans
    ((ENNReal.tsum_le_tsum (fun k=>positiveColumnMass_pow_le E 2⁻¹ hE k i c)).trans_eq ENNReal.tsum_geometric_two)
end ActualCountableColorPath
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveEntryMass_add
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_add
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_add
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveEntryMass_scale
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_scale
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_scale
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveEntryMass_adj
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_adj
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_adj
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveRowMass_powerSeries_half
#print axioms Step17Source.Occupied.Marked.ActualCountableColorPath.positiveColumnMass_powerSeries_half
