import ActualOrdinaryX0ResiduePhaseMatrix432
import ActualFlagshipBareRectC3C4Chronological432

/-! Exact actual physical P3/P4 root-count leaf. The residue
carrier N=L is used only for finite counting, not gauge sampling.
Every fixed lifted relative shift permutes the one L^4 residue
set, and the fine dual Cauchy factor is L^2, not L^4. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def actualFlagshipRootResidueShift432 (step:ActualOrdinaryHistoryStep)(z:LiftVector):
    Paper.Lattice (actualOrdinaryResiduePeriod432 step) ≃
      Paper.Lattice (actualOrdinaryResiduePeriod432 step) where
  toFun x:=actualOrdinaryPeriodicLift x z
  invFun x:=actualOrdinaryPeriodicLift x (-z)
  left_inv x:=by
    funext i
    simp [actualOrdinaryPeriodicLift,Pi.neg_apply,Int.cast_neg]
  right_inv x:=by
    funext i
    simp [actualOrdinaryPeriodicLift,Pi.neg_apply,Int.cast_neg]

theorem actualFlagshipRootResidueShiftSum432 (step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(a:Paper.Lattice (actualOrdinaryResiduePeriod432 step)→ℝ):
    (∑r,a (actualOrdinaryPeriodicLift r z))=∑r,a r:=by
  exact Equiv.sum_comp (actualFlagshipRootResidueShift432 step z) a

theorem actualFlagshipRootResidueCard432 (step:ActualOrdinaryHistoryStep):
    Fintype.card (Paper.Lattice (actualOrdinaryResiduePeriod432 step))=step.L^4:=by
  unfold Paper.Lattice actualOrdinaryResiduePeriod432
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

/-- Exact physical residue Cauchy square before-L: one sum
over L^4 fine residues, no normalized or duplicated fine norm.
Any finite spin/axis/color type is separately a fixed constant. -/
theorem actualFlagshipRootResidueCauchy432 (step:ActualOrdinaryHistoryStep)
    (a:Paper.Lattice (actualOrdinaryResiduePeriod432 step)→ℝ):
    (∑r,|a r|)^2≤(step.L:ℝ)^4*(∑r,|a r|^2):=by
  let S:=Paper.Lattice (actualOrdinaryResiduePeriod432 step)
  have hN:0≤∑r:S,∑s:S,(|a r|-|a s|)^2:=
    Finset.sum_nonneg (fun r _=>Finset.sum_nonneg (fun s _=>sq_nonneg _))
  have he:(∑r:S,∑s:S,(|a r|-|a s|)^2)=
    2*(Fintype.card S:ℝ)*(∑r:S,|a r|^2)-2*(∑r:S,|a r|)^2:=by
    have hh (r s:S):(|a r|-|a s|)^2=|a r|^2+|a s|^2-2*|a r|*|a s|:=by ring
    simp_rw [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,
      ←Finset.sum_mul,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [he] at hN
  have hc:(Fintype.card S:ℝ)=(step.L:ℝ)^4:=by
    dsimp [S]
    exact_mod_cast actualFlagshipRootResidueCard432 step
  rw [hc] at hN
  linarith

/-- The same Cauchy bound after any one actual lifted path
read has shifted its root. No new root or relative-path count. -/
theorem actualFlagshipRootResidueShiftCauchy432 (step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(a:Paper.Lattice (actualOrdinaryResiduePeriod432 step)→ℝ):
    (∑r,|a (actualOrdinaryPeriodicLift r z)|)^2≤
      (step.L:ℝ)^4*(∑r,|a r|^2):=by
  rw [actualFlagshipRootResidueShiftSum432 step z (fun r=>|a r|)]
  exact actualFlagshipRootResidueCauchy432 step a

end Step17Source.Occupied.Marked
