import ActualOldRegisteredSignedAffectedClosure432
import Step05ActualFirstRoughDefectSplitPrice432
import OriginalActualNativeReserveFromCarry851

/-! Actual old ordinary selected raw rows have mixed fine M_f and
single coarse M_n,N. Before-L rough Gram cap splits the fine and
coarse prices, never multiplies a combined maximum row and column.
Literal clipped carry bound from actual ellc. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeReserveFromCarry851 XuGap.ActualPhysicalCarryPrice851
noncomputable section
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (X:I)

theorem actualOldRegisteredCarryCap432(Lcap:ℝ)(hL:0≤Lcap)(hTc:0≤X.tc)(hfit:X.tc≤2*X.t)
    (hell:∀p:C,∀a:Fin 3,∑q:C×Fin 3,|X.ellc (p,a) q|*Real.exp (X.dc p q.1/X.rsel)≤Lcap)
    (q:CC C):|carry X.eval q|≤2*carryCap X Lcap*X.t:=by
  have h:=evalCarryAbs X hTc Lcap hL hell q
  have hh:=mul_le_mul_of_nonneg_right hfit (carryCapNonneg X Lcap)
  unfold carryCap at *
  nlinarith

theorem actualOldRegisteredRoughDefect432(a:CC C)(mfr mfc mnr mnc nr nc:ℝ)
    (hmfr:∀p:FC F,∑q:CC C,|X.M (.inl p) q|≤mfr)
    (hmfc:∑p:FC F,|X.M (.inl p) a|≤mfc)
    (hmnr:∀p:BC B,∑q:CC C,|X.M (.inr p) q|≤mnr)
    (hmnc:∑p:BC B,|X.M (.inr p) a|≤mnc)
    (hnr:∀p:K,∑q:CC C,|X.N p q|≤nr)
    (hnc:∑p:K,|X.N p a|≤nc)
    (hmf:0≤mfr)(hmn:0≤mnr)(hn:0≤nr):
    ∑q:CC C,|defectMatrix X.eval a q|≤1+(mfc*mfr+mnc*mnr)+nc*nr:=by
  classical
  have hM:=actualPhysicalSplitGramAbsRow432 X.eval.M a mfr mfc mnr mnc hmfr hmfc hmnr hmnc hmf hmn
  have hN:=actualPhysicalGramAbsRow432 X.eval.N a nr nc hnr hnc hn
  have hId:(∑q:CC C,|((1:Matrix (CC C) (CC C) ℝ) a q)|)=1:=by simp [Matrix.one_apply]
  calc
    _≤∑q:CC C,(|((1:Matrix (CC C) (CC C) ℝ) a q)|+
      |(X.eval.Mᵀ*X.eval.M) a q|+|(X.eval.Nᵀ*X.eval.N) a q|):=by
      apply Finset.sum_le_sum
      intro q _
      simp only [defectMatrix,Matrix.sub_apply]
      exact (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
    _≤_:=by simp only [Finset.sum_add_distrib,hId];linarith

end
end Step17Source.Occupied.Marked
