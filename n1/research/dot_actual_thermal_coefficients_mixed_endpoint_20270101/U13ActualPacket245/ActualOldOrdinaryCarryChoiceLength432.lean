import ActualOldOrdinaryShiftedEndCellCauchy432
import ActualOldOrdinaryShiftCarryLength432
/-! Every candidate in the exact sixteen carry partition obeys
the same L|carry|₁≤|u|₁+4L bound, even an empty fiber. Thus shell
estimates can sum the finite Bool roster without introducing a
new independently chosen displacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryCarryChoiceAxisLength432(L:ℕ)(hL:0<L)(u:LiftVector)(b:Fin 4→Bool)(i:Fin 4):
    L*(actualOldOrdinaryCarryFromChoice432 L u b i).natAbs≤(u i).natAbs+L:=by
  have hLi:0<(L:ℤ):=by exact_mod_cast hL
  let r:=u i%(L:ℤ)
  have hr:0≤r∧r<L:=⟨Int.emod_nonneg _ hLi.ne',Int.emod_lt_of_pos _ hLi⟩
  have he:r+(L:ℤ)*(u i/(L:ℤ))=u i:=Int.emod_add_mul_ediv _ _
  unfold actualOldOrdinaryCarryFromChoice432
  by_cases hb:b i
  · rw [if_pos hb]
    have hc:(L:ℤ)*(u i/(L:ℤ)+1)=u i+((L:ℤ)-r):=by rw [mul_add,mul_one];omega
    have hn:((L:ℤ)-r).natAbs≤L:=by omega
    have hh:=Int.natAbs_add_le (u i) ((L:ℤ)-r)
    rw [←hc,Int.natAbs_mul,Int.natAbs_natCast] at hh
    omega
  · rw [if_neg hb,add_zero]
    have hc:(L:ℤ)*(u i/(L:ℤ))=u i+(-r):=by omega
    have hn:(-r).natAbs≤L:=by omega
    have hh:=Int.natAbs_add_le (u i) (-r)
    rw [←hc,Int.natAbs_mul,Int.natAbs_natCast] at hh
    omega

theorem actualOldOrdinaryCarryChoiceLength432(L:ℕ)(hL:0<L)(u:LiftVector)(b:Fin 4→Bool):
    (actualOrdinaryEllCoverLength432 (actualOldOrdinaryCarryFromChoice432 L u b):ℝ)≤
      (actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)+4:=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hn:L*actualOrdinaryEllCoverLength432 (actualOldOrdinaryCarryFromChoice432 L u b)≤
      actualOrdinaryEllCoverLength432 u+4*L:=by
    unfold actualOrdinaryEllCoverLength432
    rw [Finset.mul_sum]
    calc
      _≤∑i:Fin 4,((u i).natAbs+L):=Finset.sum_le_sum (fun i _=>actualOldOrdinaryCarryChoiceAxisLength432 L hL u b i)
      _=_:=by simp [Finset.sum_add_distrib]
  have hR:(L:ℝ)*(actualOrdinaryEllCoverLength432 (actualOldOrdinaryCarryFromChoice432 L u b):ℝ)≤
      (actualOrdinaryEllCoverLength432 u:ℝ)+4*(L:ℝ):=by exact_mod_cast hn
  rw [show (actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)+4=
      ((actualOrdinaryEllCoverLength432 u:ℝ)+4*(L:ℝ))/(L:ℝ) by field_simp [hLr.ne']]
  exact (le_div_iff₀ hLr).mpr (by nlinarith)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryCarryChoiceAxisLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryCarryChoiceLength432
