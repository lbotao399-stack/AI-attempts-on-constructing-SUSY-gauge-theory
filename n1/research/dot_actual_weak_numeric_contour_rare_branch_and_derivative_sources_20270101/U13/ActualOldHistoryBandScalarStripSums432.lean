import ActualOldHistoryBandScalarStripProfile432

/-! Actual complete scalar T/E labelled Fourier budgets.
Transport's 24 order tags cancel its divisor. Error's two
order tags and 4 intermediate spin tags leave exactly
32 Kη C² times polynomial spare and squared lift mass.
Real Summable follows from finite ENNReal Tonelli, never
from a divergent default real tsum. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section

theorem actualOldLiftExpENNRealSum432(δ:ℝ)(hδ:0<δ):
    (∑'d:LiftVector,ENNReal.ofReal (Real.exp(-δ*(actualOldLiftNormOne432 d:ℝ))))=
      ENNReal.ofReal (actualOldHistoryLiftExpMass432 δ):=by
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>(Real.exp_pos _).le)
    (actualOldLiftExpGeometricSummable432 δ hδ)]
  exact congrArg ENNReal.ofReal (actualOldLiftExpGeometricSum432 δ hδ)

theorem actualOldHistoryTransportStripENNRealSum432(C σ w:ℝ)(hC:0≤C)(hδ:0<σ-w):
    (∑'p:ActualOccupiedFourierPath,ENNReal.ofReal (actualOldHistoryTransportStripPathPrice432 C σ w p))=
      ENNReal.ofReal (4*C*actualOldHistoryLiftExpMass432 (σ-w)):=by
  unfold actualOldHistoryTransportStripPathPrice432 ActualOccupiedFourierPath
  simp_rw [ENNReal.ofReal_mul (show 0≤4*C/24 by positivity)]
  rw [ENNReal.tsum_prod]
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_perm,Fintype.card_fin]
  norm_num
  rw [←ENNReal.tsum_mul_left,actualOldLiftExpENNRealSum432 (σ-w) hδ]
  rw [←ENNReal.ofReal_mul (by positivity : 0≤4*C/24)]
  -- 24 equal order labels: exactly the genuine divisor.
  simp [nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),mul_assoc]
  ring

theorem actualOldHistoryTransportStripSummable432(C σ w:ℝ)(hC:0≤C)(hδ:0<σ-w):
    Summable(actualOldHistoryTransportStripPathPrice432 C σ w):=by
  have hTop:(∑'p:ActualOccupiedFourierPath,ENNReal.ofReal (actualOldHistoryTransportStripPathPrice432 C σ w p))≠∞:=by
    rw [actualOldHistoryTransportStripENNRealSum432 C σ w hC hδ];exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hTop).congr
    (fun p=>ENNReal.toReal_ofReal (by unfold actualOldHistoryTransportStripPathPrice432;positivity))

theorem actualOldHistoryTransportScalarStripSum432(C σ a:ℝ)(stride:ℕ)(hC:0≤C)(hδ:0<σ-a*stride):
    Summable(actualOldHistoryTransportScalarPathPrice432 stride a (actualOldHistoryStripProfile432 C σ)) ∧
    (∑'p,actualOldHistoryTransportScalarPathPrice432 stride a (actualOldHistoryStripProfile432 C σ) p)=
      4*C*actualOldHistoryLiftExpMass432 (σ-a*stride):=by
  simp_rw [actualOldHistoryTransportScalarStripEq432]
  have hS:=actualOldHistoryTransportStripSummable432 C σ (a*stride) hC hδ
  refine ⟨hS,?_⟩
  have h:=congrArg ENNReal.toReal (actualOldHistoryTransportStripENNRealSum432 C σ (a*stride) hC hδ)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun p=>by unfold actualOldHistoryTransportStripPathPrice432;positivity) hS] at h
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun p=>by unfold actualOldHistoryTransportStripPathPrice432;positivity)),
    ENNReal.toReal_ofReal] at h
  · exact h
  · unfold actualOldHistoryLiftExpMass432
    positivity

/-- Actual error dominating scalar has TWO separate complete
signed lifts, each independent order permutation, and the
finite 4-valued intermediate spin label. -/
theorem actualOldHistoryErrorStripENNRealSum432(C ε K η:ℝ)(hC:0≤C)(hε:0<ε)(hK:0≤K)(hη:0≤η):
    (∑'p:ActualOccupiedTwoBandPaths×Fin 4,ENNReal.ofReal (actualOldHistoryErrorStripPathPrice432 C ε K η p))=
      ENNReal.ofReal (32*C^2*K*η*(actualOldHistoryBandPolySpare432 ε)^2*
        (actualOldHistoryLiftExpMass432 ε)^2):=by
  let A:ℝ:=8*C^2*K*η*(actualOldHistoryBandPolySpare432 ε)^2/(24:ℝ)^2
  have hA:0≤A:=by unfold A;positivity
  let F:=fun z:LiftVector=>ENNReal.ofReal (Real.exp(-ε*(actualOldLiftNormOne432 z:ℝ)))
  change (∑'p:((LiftVector×Equiv.Perm (Fin 4))×(LiftVector×Equiv.Perm (Fin 4)))×Fin 4,
    ENNReal.ofReal (A*Real.exp(-ε*(actualOldLiftNormOne432 p.1.1.1:ℝ))*
      Real.exp(-ε*(actualOldLiftNormOne432 p.1.2.1:ℝ))))=_
  simp_rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_pos _).le),ENNReal.ofReal_mul hA]
  simp_rw [ENNReal.tsum_prod]
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_fin,Fintype.card_perm]
  -- 4 spin indices, 24² order labels, two independent Z⁴ sums.
  norm_num
  simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,actualOldLiftExpENNRealSum432 ε hε]
  simp [nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),mul_assoc,mul_left_comm,mul_comm]
  unfold A
  ring

theorem actualOldHistoryErrorStripSummable432(C ε K η:ℝ)(hC:0≤C)(hε:0<ε)(hK:0≤K)(hη:0≤η):
    Summable(actualOldHistoryErrorStripPathPrice432 C ε K η):=by
  have hTop:(∑'p:ActualOccupiedTwoBandPaths×Fin 4,ENNReal.ofReal (actualOldHistoryErrorStripPathPrice432 C ε K η p))≠∞:=by
    rw [actualOldHistoryErrorStripENNRealSum432 C ε K η hC hε hK hη]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hTop).congr
    (fun p=>ENNReal.toReal_ofReal (by unfold actualOldHistoryErrorStripPathPrice432;positivity))

theorem actualOldHistoryErrorScalarStripSumBound432(C σ a K η:ℝ)(stride:ℕ)
    (hC:0≤C)(ha:0≤a)(hK:0≤K)(hη:0≤η)(hε:0<(σ-2*a*stride)/2):
    Summable(actualOldHistoryErrorScalarPathPrice432 stride a η K (actualOldHistoryStripProfile432 C σ)) ∧
    (∑'p,actualOldHistoryErrorScalarPathPrice432 stride a η K (actualOldHistoryStripProfile432 C σ) p)≤
      32*C^2*K*η*(actualOldHistoryBandPolySpare432 ((σ-2*a*stride)/2))^2*
        (actualOldHistoryLiftExpMass432 ((σ-2*a*stride)/2))^2:=by
  let ε:ℝ:=(σ-2*a*stride)/2
  let f:=actualOldHistoryErrorScalarPathPrice432 stride a η K (actualOldHistoryStripProfile432 C σ)
  let g:=actualOldHistoryErrorStripPathPrice432 C ε K η
  have h0:∀p,0≤f p:=by intro p;unfold f actualOldHistoryErrorScalarPathPrice432 actualOldHistoryStripProfile432;positivity
  have hg0:∀p,0≤g p:=by intro p;unfold g actualOldHistoryErrorStripPathPrice432;positivity
  have hg:=actualOldHistoryErrorStripSummable432 C ε K η hC hε hK hη
  have hbound:=actualOldHistoryErrorScalarStripBound432 C σ a K η stride hC ha hK hη hε
  have hf:=Summable.of_nonneg_of_le h0 hbound hg
  refine ⟨hf,(hf.tsum_le_tsum hbound hg).trans_eq ?_⟩
  have he:=congrArg ENNReal.toReal (actualOldHistoryErrorStripENNRealSum432 C ε K η hC hε hK hη)
  rw [←ENNReal.ofReal_tsum_of_nonneg hg0 hg,ENNReal.toReal_ofReal (tsum_nonneg hg0),
    ENNReal.toReal_ofReal] at he
  · exact he
  · positivity

end
end Step17Source.Occupied.Marked
