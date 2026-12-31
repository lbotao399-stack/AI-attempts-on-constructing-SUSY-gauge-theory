import ActualOrdinaryX0ResiduePhaseMatrix432

/-! Relative complex variation of each actual stored read in the
same residue occurrence bank. The phase displacement is bounded
by the true admitted rectangle size divided by L. No change of
path keys, weights, or physical shifted support. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

def actualX0ResidueDisplacement432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step)(i:Fin 4):ℝ:=
  ((actualOrdinaryStationaryRectangleLift432 step z i:ℝ)-
    (actualOrdinaryStationaryOffset step.L x i:ℝ))/(step.L:ℝ)

def actualX0ResidueRealMomentum432 (p:HistMomentum):HistMomentum:=fun i=>((p i).re:ℂ)
def actualX0ResidueImagSize432 (p:HistMomentum):ℝ:=∑i:Fin 4,|(p i).im|
def actualX0ResidueDisplacementCap432 (step:ActualOrdinaryHistoryStep):ℝ:=step.J+4

theorem actualX0ResidueDisplacementBound432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step)(i:Fin 4):
    |actualX0ResidueDisplacement432 step x z i|≤actualX0ResidueDisplacementCap432 step:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hz:|(actualOrdinaryStationaryRectangleLift432 step z i:ℝ)|≤
      (actualOrdinaryStationaryPatchRadius432 step:ℝ):=by
    exact_mod_cast actualOrdinaryStationaryRectangleLiftBounds432 step z i
  have hx:|(actualOrdinaryStationaryOffset step.L x i:ℝ)|≤(step.L:ℝ):=by
    have hm:=Nat.mod_lt (x i).val step.hL
    unfold actualOrdinaryStationaryOffset
    exact_mod_cast (show |((x i).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ) by omega)
  have hR:(actualOrdinaryStationaryPatchRadius432 step:ℝ)≤(step.J+3:ℝ)*(step.L:ℝ):=by
    unfold actualOrdinaryStationaryPatchRadius432
    exact_mod_cast (Nat.sub_le ((step.J+3)*step.L) 1)
  unfold actualX0ResidueDisplacement432 actualX0ResidueDisplacementCap432
  rw [abs_div,abs_of_pos hL]
  apply (div_le_iff₀ hL).mpr
  linarith [abs_sub_le (actualOrdinaryStationaryRectangleLift432 step z i:ℝ) _ 0]

def actualX0ResiduePhaseRealShift432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step):ℝ:=
  -(∑i:Fin 4,(p i).im*actualX0ResidueDisplacement432 step x z i)

theorem actualX0ResiduePhaseRealShiftBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step):
    |actualX0ResiduePhaseRealShift432 step p x z|≤
      actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p:=by
  unfold actualX0ResiduePhaseRealShift432 actualX0ResidueImagSize432
  rw [abs_neg,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,mul_comm (actualX0ResidueDisplacementCap432 step)]
  exact mul_le_mul_of_nonneg_left (actualX0ResidueDisplacementBound432 step x z i) (abs_nonneg _)

theorem actualX0ResiduePhaseRatio432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step):
    actualOrdinaryX0TruePhase432 step p x z=
      actualOrdinaryX0TruePhase432 step (actualX0ResidueRealMomentum432 p) x z*
      (Real.exp (actualX0ResiduePhaseRealShift432 step p x z):ℂ):=by
  unfold actualOrdinaryX0TruePhase432 actualX0ResidueRealMomentum432 actualX0ResiduePhaseRealShift432
  rw [←Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  unfold actualX0ResidueDisplacement432
  push_cast
  simp_rw [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show p i=((p i).re:ℂ)+Complex.I*((p i).im:ℂ) by apply Complex.ext <;> simp]
  rw [←mul_assoc,Complex.I_mul_I]
  ring

theorem actualX0ResiduePhaseDifference432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1):
    ‖actualOrdinaryX0TruePhase432 step p x z-
      actualOrdinaryX0TruePhase432 step (actualX0ResidueRealMomentum432 p) x z‖≤
      2*actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p:=by
  let t:=actualX0ResiduePhaseRealShift432 step p x z
  have ht:=actualX0ResiduePhaseRealShiftBound432 step p x z
  have ht1:|t|≤1:=ht.trans hSmall
  rw [actualX0ResiduePhaseRatio432,←mul_sub_one, norm_mul,
    actualOrdinaryX0TruePhaseRealNorm432 step _ (by intro i; simp [actualX0ResidueRealMomentum432]),
    one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real]
  exact (Real.abs_exp_sub_one_le ht1).trans (by linarith [ht])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResiduePhaseDifference432
