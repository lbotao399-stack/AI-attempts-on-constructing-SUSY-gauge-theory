import ActualOrdinaryStationaryNextQuarticResidual432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Exact physical complete tree Gram square: the actual E1
linear rows are Ltree, not the selected finite covariance. Expand
the two finite active sums before any normal equation. -/
theorem actualOrdinaryTreeGramSquare432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (a:actualOrdinaryStationaryActive T→ℝ):
    let L:=actualOrdinaryStationaryLtree gaugeHs step row data cutF T
    let H:=actualOrdinaryStationaryHtree gaugeHs step row data cutF T
    (∑ i:ActualOrdinaryStationaryRow N M,(∑ j,L i j*a j)^2)=
      ∑ j:actualOrdinaryStationaryActive T,a j*(H *ᵥ a) j:=by
  classical
  let L:=actualOrdinaryStationaryLtree gaugeHs step row data cutF T
  change (∑ i,(∑ j,L i j*a j)^2)=∑ j,a j*((Lᵀ*L) *ᵥ a) j
  calc
    _=∑ i,∑ j,a j*(L i j*(∑ k,L i k*a k)):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=∑ j,∑ i,a j*(L i j*(∑ k,L i k*a k)):=Finset.sum_comm
    _=∑ j,a j*(∑ i,L i j*(∑ k,L i k*a k)):=by
      simp_rw [Finset.mul_sum]
    _=∑ j,a j*(∑ k,(∑ i,L i j*L i k)*a k):=by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=_:=by simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply]

/-- Exact stationary quartic elimination evaluated on the
literal complete signed actual tree-cumulative force. The true
positive full Hessian supplies the stated inverse read; no selected
precision or generic unrelated Hessian is introduced. -/
theorem actualOrdinaryStationaryQuarticEliminate432 {K3:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (B:FirstStationaryPotential M)
    (hsolve:
      let A:=actualOrdinaryStationaryAtree gaugeHs step T B
      let F:=actualOrdinaryStationaryForce2 gaugeHs step row data cutF T record3 A B
      let H:=actualOrdinaryStationaryHtree gaugeHs step row data cutF T
      H *ᵥ (H⁻¹ *ᵥ F)=F):
    let A:=actualOrdinaryStationaryAtree gaugeHs step T B
    let F:=actualOrdinaryStationaryForce2 gaugeHs step row data cutF T record3 A B
    let H:=actualOrdinaryStationaryHtree gaugeHs step row data cutF T
    let L:=actualOrdinaryStationaryLtree gaugeHs step row data cutF T
    let a2:=-(H⁻¹ *ᵥ F)
    (1/2:ℝ)*(∑ i:ActualOrdinaryStationaryRow N M,(∑ j,L i j*a2 j)^2)+
      (∑ j:actualOrdinaryStationaryActive T,F j*a2 j)=
    -(1/2:ℝ)*∑ j:actualOrdinaryStationaryActive T,F j*(H⁻¹ *ᵥ F) j:=by
  classical
  let A:=actualOrdinaryStationaryAtree gaugeHs step T B
  let F:=actualOrdinaryStationaryForce2 gaugeHs step row data cutF T record3 A B
  let H:=actualOrdinaryStationaryHtree gaugeHs step row data cutF T
  let L:=actualOrdinaryStationaryLtree gaugeHs step row data cutF T
  let a2:=-(H⁻¹ *ᵥ F)
  change (1/2:ℝ)*(∑ i,(∑ j,L i j*a2 j)^2)+(∑ j,F j*a2 j)=_
  have hGram:=actualOrdinaryTreeGramSquare432 gaugeHs step row data cutF T a2
  change (∑ i,(∑ j,L i j*a2 j)^2)=∑ j,a2 j*(H *ᵥ a2) j at hGram
  change H *ᵥ (H⁻¹ *ᵥ F)=F at hsolve
  have hs:H *ᵥ a2= -F:=by
    funext j
    have he:=congrFun hsolve j
    change (H *ᵥ (-(H⁻¹ *ᵥ F))) j=(-F) j
    simp only [Matrix.mulVec,dotProduct,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    exact congrArg Neg.neg he
  rw [hGram,hs]
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  have ha: (∑ j:actualOrdinaryStationaryActive T,a2 j*F j)=∑ j,F j*a2 j:=by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ha]
  have hb:(∑ j:actualOrdinaryStationaryActive T,F j*a2 j)=
      -(∑ j:actualOrdinaryStationaryActive T,F j*(H⁻¹ *ᵥ F) j):=by
    simp [a2,mul_neg,Finset.sum_neg_distrib]
  rw [hb]
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryTreeGramSquare432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryStationaryQuarticEliminate432
