import ActualHistoryAliasBoxDecay432
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Original smooth ordinary cell has the exact physical fine
residue/spin roster (4 L^4, no period). Actual pointwise coefficient
envelope converts to original both-end L2 scale, separately at
fine difference orders ν=0 and ν=1. Analytic E readback separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000
abbrev ActualOldOrdinaryFineCell432(L:ℕ):=HistAlias L×Fin 4

theorem actualOldOrdinaryFineCellCard432(L:ℕ):
    Fintype.card (ActualOldOrdinaryFineCell432 L)=4*L^4:=by
  simp [ActualOldOrdinaryFineCell432,HistAlias,Fintype.card_fun,Nat.mul_comm]

theorem actualOldOrdinaryFineCellL2Price432 (L:ℕ)(hL:0<L)(ν:ℕ)(C:ℝ)(hC:0≤C)
    (f:ActualOldOrdinaryFineCell432 L→ℂ)
    (h:∀r,‖f r‖≤C/((L:ℝ)^(ν+1)*Real.sqrt L)):
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖^2)≤
      2*C*Real.sqrt L/(L:ℝ)^ν:=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  let a:=C/((L:ℝ)^(ν+1)*Real.sqrt L)
  have ha:0≤a:=by dsimp [a];positivity
  have hs:(∑r:ActualOldOrdinaryFineCell432 L,‖f r‖^2)≤(4*(L:ℝ)^4)*a^2:=by
    calc
      _≤∑r:ActualOldOrdinaryFineCell432 L,a^2:=Finset.sum_le_sum (fun r _=>pow_le_pow_left₀ (norm_nonneg _) (h r) 2)
      _=_:=by rw [Finset.sum_const,Finset.card_univ,actualOldOrdinaryFineCellCard432,nsmul_eq_mul];push_cast; ring
  have hsqrt:Real.sqrt ((4*(L:ℝ)^4)*a^2)=2*(L:ℝ)^2*a:=by
    rw [show (4:ℝ)*(L:ℝ)^4*a^2=(2*(L:ℝ)^2*a)^2 by ring,Real.sqrt_sq (by positivity)]
  calc
    _≤Real.sqrt ((4*(L:ℝ)^4)*a^2):=Real.sqrt_le_sqrt hs
    _=2*(L:ℝ)^2*a:=hsqrt
    _=_:=by
      dsimp [a];rw [pow_succ]
      field_simp [hLr.ne',ne_of_gt (Real.sqrt_pos.2 hLr)]
      rw [Real.sq_sqrt hLr.le] <;> ring

theorem actualOldOrdinaryFineCellL2PairPrice432(L:ℕ)(hL:0<L)(ν₁ ν₂:ℕ)(C₁ C₂:ℝ)(hC₁:0≤C₁)(hC₂:0≤C₂)
    (f g:ActualOldOrdinaryFineCell432 L→ℂ)(e:ActualOldOrdinaryFineCell432 L≃ActualOldOrdinaryFineCell432 L)
    (hf:∀r,‖f r‖≤C₁/((L:ℝ)^(ν₁+1)*Real.sqrt L))
    (hg:∀r,‖g r‖≤C₂/((L:ℝ)^(ν₂+1)*Real.sqrt L)):
    (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖*‖g (e r)‖)≤4*C₁*C₂*(L:ℝ)/(L:ℝ)^(ν₁+ν₂):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hfg:=actualOldOrdinaryFineCellL2Price432 L hL ν₁ C₁ hC₁ f hf
  have hgg:=actualOldOrdinaryFineCellL2Price432 L hL ν₂ C₂ hC₂ (fun r=>g (e r)) (fun r=>hg (e r))
  calc
    _≤Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖f r‖^2)*
        Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖g (e r)‖^2):=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r=>‖f r‖) (fun r=>‖g (e r)‖)
    _≤(2*C₁*Real.sqrt L/(L:ℝ)^ν₁)*(2*C₂*Real.sqrt L/(L:ℝ)^ν₂):=
      mul_le_mul hfg hgg (Real.sqrt_nonneg _) (by positivity)
    _=_:=by
      rw [pow_add]
      field_simp [hLr.ne']
      rw [Real.sq_sqrt hLr.le] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineCellCard432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineCellL2Price432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryFineCellL2PairPrice432
