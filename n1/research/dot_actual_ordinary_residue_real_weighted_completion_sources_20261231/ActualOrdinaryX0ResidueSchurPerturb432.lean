import ActualOrdinaryX0ResiduePhasePerturb432

/-! The actual complete X0 residue matrix perturbation is
bounded before signed sums by its true first+mean majorant.
This supplies the relative complex Schur price. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

private theorem actualPhysicalOccurrenceDifferenceBound432
    {K R C:Type}[Fintype K][DecidableEq R][DecidableEq C]
    (src:K→R)(dst:K→C)(sgn sgn':K→ℂ)(w m:ℝ)
    (hw:0≤w)(hm:0≤m)(h:∀k,‖sgn k-sgn' k‖≤m)(r:R)(c:C):
    ‖actualPhysicalOccurrenceMatrix432 src dst sgn w r c-
      actualPhysicalOccurrenceMatrix432 src dst sgn' w r c‖≤
      m*actualPhysicalOccurrenceMajorant432 src dst w r c:=by
  unfold actualPhysicalOccurrenceMatrix432 actualPhysicalOccurrenceMajorant432
  rw [←mul_sub,←Finset.sum_sub_distrib,norm_mul,Complex.norm_real,abs_of_nonneg hw]
  have hsum:(∑k:K,‖(if src k=r∧dst k=c then sgn k else 0)-
      (if src k=r∧dst k=c then sgn' k else 0)‖)≤
      ∑k:K,m*(if src k=r∧dst k=c then 1 else 0):=by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk:src k=r∧dst k=c <;> simp [hk,h k]
  calc
    _≤w*(∑k:K,m*(if src k=r∧dst k=c then 1 else 0)):=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum) hw
    _=_:=by rw [←Finset.mul_sum]; ring

def actualX0ResidueDifferenceCap432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):ℝ:=
  2*actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p

theorem actualX0ResidueDifferenceMajorant432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4):
    ‖actualX0ResiduePhaseMatrix432 step p x e-
      actualX0ResiduePhaseMatrix432 step (actualX0ResidueRealMomentum432 p) x e‖≤
      actualX0ResidueDifferenceCap432 step p*
        actualX0CenteredOccurrenceMajorant432 (M:=1) step x e:=by
  unfold actualX0ResiduePhaseMatrix432 actualX0CenteredOccurrenceMajorant432
  simp only [Matrix.sub_apply,Matrix.add_apply]
  rw [show ∀a b c d:ℂ,a-b-(c-d)=(a-c)-(b-d) by intros; ring]
  apply (norm_sub_le _ _).trans
  rw [mul_add]
  apply add_le_add
  · apply actualPhysicalOccurrenceDifferenceBound432
    · unfold actualX0FirstBankWeight432; positivity
    · unfold actualX0ResidueDifferenceCap432 actualX0ResidueDisplacementCap432 actualX0ResidueImagSize432
      positivity
    · intro q
      unfold actualX0ResidueFirstPhaseSign432
      rw [←mul_sub,norm_mul]
      have hs:‖actualX0FirstBankSign432 step q‖=1:=by
        unfold actualX0FirstBankSign432 actualRectAxisSign432
        split <;> norm_num
      rw [hs,one_mul]
      exact actualX0ResiduePhaseDifference432 step p q.2.1
        (actualX0FirstStoredEdge432 step q.1 q.2) hSmall
  · apply actualPhysicalOccurrenceDifferenceBound432
    · unfold actualX0MeanBankWeight432; positivity
    · unfold actualX0ResidueDifferenceCap432 actualX0ResidueDisplacementCap432 actualX0ResidueImagSize432
      positivity
    · intro q
      unfold actualX0ResidueMeanPhaseSign432
      rw [←mul_sub,norm_mul]
      have hs:‖actualX0MeanBankSign432 step q‖=1:=by
        unfold actualX0MeanBankSign432 actualRectAxisSign432
        split <;> norm_num
      rw [hs,one_mul]
      exact actualX0ResiduePhaseDifference432 step p q.2.1
        (actualX0MeanStoredEdge432 step q.1 q.2) hSmall

theorem actualX0ResidueDifferenceSchur432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hJ:0<step.J)
    (u:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ):
    (∑x:Paper.Lattice (actualOrdinaryResiduePeriod432 step),
      ‖((actualX0ResiduePhaseMatrix432 step p-
        actualX0ResiduePhaseMatrix432 step (actualX0ResidueRealMomentum432 p)).mulVec u) x‖^2)≤
      (actualX0ResidueDifferenceCap432 step p)^2*
      (16*((ActualStationarySide432 step-1:ℕ):ℝ)*(ActualStationarySide432 step:ℝ)*
        ((2*step.J+6:ℕ):ℝ)^4)*∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,‖u e‖^2:=by
  let C:=actualX0ResidueDifferenceCap432 step p
  let B:=actualX0CenteredOccurrenceMajorant432 (N:=actualOrdinaryResiduePeriod432 step) (M:=1) step
  have hC:0≤C:=by unfold C actualX0ResidueDifferenceCap432 actualX0ResidueDisplacementCap432 actualX0ResidueImagSize432; positivity
  have hNM:(actualOrdinaryResiduePeriod432 step).val=step.L*(1:ℕ+).val:=by simp [actualOrdinaryResiduePeriod432]
  have hrow (x): (∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,(C • B) x e)≤
      C*(8*((ActualStationarySide432 step-1:ℕ):ℝ)):=by
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (actualX0CenteredOccurrenceRowBound432 (M:=1) step x) hC
  have hcol (e): (∑x:Paper.Lattice (actualOrdinaryResiduePeriod432 step),(C • B) x e)≤
      C*(2*(ActualStationarySide432 step:ℝ)*((2*step.J+6:ℕ):ℝ)^4):=by
    simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (actualX0CenteredOccurrenceColBound432 step hNM hJ e) hC
  have h:=actualPhysicalWeightedSchurSquare432
    (actualX0ResiduePhaseMatrix432 step p-
      actualX0ResiduePhaseMatrix432 step (actualX0ResidueRealMomentum432 p)) (C • B)
    _ _ (by positivity) (by positivity) (fun x e=>by
      simpa [C,B,Matrix.smul_apply,smul_eq_mul] using actualX0ResidueDifferenceMajorant432 step p hSmall x e)
    hrow hcol u
  exact h.trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResidueDifferenceSchur432
