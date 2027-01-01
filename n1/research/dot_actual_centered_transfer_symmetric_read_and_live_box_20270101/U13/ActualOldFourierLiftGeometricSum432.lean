import ActualOldHistoryContourCorrectorCompletePrice432

/-! Exact geometric sum on the actual four-integer Fourier
lift space. Negative integers retain their separate signed
labels (negative successors begin at -1, not duplicate 0).
Source-only real/ENNReal conversion and Tonelli. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section

def actualOldLiftNormOne432(z:LiftVector):ℕ:=∑i:Fin 4,(z i).natAbs

def actualOldLiftFourCoordinates432:LiftVector≃(ℤ×ℤ×ℤ×ℤ) where
  toFun z:=(z 0,z 1,z 2,z 3)
  invFun p:=![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv z:=by funext i;fin_cases i<;>rfl
  right_inv p:=by rcases p with ⟨a,b,c,d⟩;rfl

def actualOldIntGeo432(q:ℝ≥0∞):ℝ≥0∞:=
  (1-q)⁻¹+q*(1-q)⁻¹

theorem actualOldIntAbsGeometricSum432(q:ℝ≥0∞):
    (∑'z:ℤ,q^z.natAbs)=actualOldIntGeo432 q:=by
  rw [←Equiv.intEquivNatSumNat.symm.tsum_eq]
  change (∑'x:ℕ⊕ℕ,q^((Sum.elim Int.ofNat Int.negSucc x).natAbs))=_
  rw [ENNReal.tsum_sum]
  simp only [Sum.elim_inl,Sum.elim_inr,Int.natAbs_natCast,Int.natAbs_negSucc,
    actualOldIntGeo432,ENNReal.tsum_geometric,ENNReal.tsum_geometric_add_one]

theorem actualOldLiftAbsGeometricSum432(q:ℝ≥0∞):
    (∑'z:LiftVector,q^actualOldLiftNormOne432 z)=(actualOldIntGeo432 q)^4:=by
  rw [←actualOldLiftFourCoordinates432.symm.tsum_eq]
  change (∑'p:ℤ×ℤ×ℤ×ℤ,q^actualOldLiftNormOne432
    (actualOldLiftFourCoordinates432.symm p))=_
  have h:∀p:ℤ×ℤ×ℤ×ℤ,q^actualOldLiftNormOne432 (actualOldLiftFourCoordinates432.symm p)=
      q^p.1.natAbs*q^p.2.1.natAbs*q^p.2.2.1.natAbs*q^p.2.2.2.natAbs:=by
    intro p
    simp [actualOldLiftNormOne432,actualOldLiftFourCoordinates432,Fin.sum_univ_four,pow_add,mul_assoc]
  simp_rw [h,ENNReal.tsum_prod]
  simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,actualOldIntAbsGeometricSum432]
  simp [pow_succ,mul_assoc]

theorem actualOldLiftAbsGeometricFinite432(q:ℝ≥0∞)(hq:q<1):
    (∑'z:LiftVector,q^actualOldLiftNormOne432 z)≠∞:=by
  rw [actualOldLiftAbsGeometricSum432]
  have hq0:q≠∞:=ne_top_of_lt (hq.trans ENNReal.one_lt_top)
  have hs:1-q≠0:=by exact ne_of_gt (tsub_pos_of_lt hq)
  have hi:(1-q)⁻¹≠∞:=ENNReal.inv_ne_top.mpr hs
  unfold actualOldIntGeo432
  exact ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr ⟨hi,ENNReal.mul_ne_top hq0 hi⟩)

end
end Step17Source.Occupied.Marked
