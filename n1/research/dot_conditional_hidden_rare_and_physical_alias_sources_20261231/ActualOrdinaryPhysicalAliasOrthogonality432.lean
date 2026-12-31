import ActualHistoryIntegerMomentumPeriod432
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Literal physical ordinary-cell characters.  The alias index
and centered residue both have the actual Fin L roster; negative
center offsets are never saturated naturals.  The physical fine
weight L^4 below is obtained by summing all these samples once. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualAliasSlotPhase432 (L:ℕ)(a b r:Fin L):ℂ :=
  Complex.exp (Complex.I*(2*Real.pi:ℂ)*
    ((a.val:ℂ)-(b.val:ℂ))*((r.val:ℂ)-(((L-1)/2:ℕ):ℂ))/(L:ℂ))

theorem actualAliasSlotRootNeOne432 (L:ℕ)(hL:0<L)(a b:Fin L)(h:a≠b):
    Complex.exp (Complex.I*(2*Real.pi:ℂ)*
      ((a.val:ℂ)-(b.val:ℂ))/(L:ℂ))≠1:=by
  intro he
  obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp he
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have hπc:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have hz:(a.val:ℂ)-(b.val:ℂ)=(n:ℂ)*(L:ℂ):=by
    apply (mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero (by norm_num: (2:ℂ)≠0) hπc)))
    field_simp [hLc] at hn
    linear_combination hn
  have hz':(a.val:ℤ)-(b.val:ℤ)=n*(L:ℤ):=by exact_mod_cast hz
  have ha:(a.val:ℤ)<L:=by exact_mod_cast a.isLt
  have hb:(b.val:ℤ)<L:=by exact_mod_cast b.isLt
  have hL':(0:ℤ)<L:=by exact_mod_cast hL
  have hn0:n=0:=by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hneg|hpos
    · have hx:=mul_le_mul_of_nonneg_right (show n≤-1 by omega) hL'.le
      omega
    · have hx:=mul_le_mul_of_nonneg_right (show 1≤n by omega) hL'.le
      omega
  apply h
  apply Fin.ext
  rw [hn0] at hz'
  omega

theorem actualAliasSlotPhaseSum432 (L:ℕ)(hL:0<L)(a b:Fin L):
    (∑r:Fin L,actualAliasSlotPhase432 L a b r)=if a=b then (L:ℂ) else 0:=by
  by_cases hab:a=b
  · subst b; simp [actualAliasSlotPhase432]
  · rw [if_neg hab]
    let q:=Complex.exp (Complex.I*(2*Real.pi:ℂ)*
      ((a.val:ℂ)-(b.val:ℂ))/(L:ℂ))
    have hq:q≠1:=actualAliasSlotRootNeOne432 L hL a b hab
    have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
    have hPow:q^L=1:=by
      dsimp [q]
      rw [←Complex.exp_nat_mul]
      rw [show (L:ℂ)*(Complex.I*(2*Real.pi:ℂ)*
        ((a.val:ℂ)-(b.val:ℂ))/(L:ℂ))=
        (((a.val:ℤ)-(b.val:ℤ)):ℂ)*(2*Real.pi*Complex.I) by push_cast;field_simp [hLc];ring]
      rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
    have hsum:(∑r:Fin L,q^r.val)=0:=by
      apply (mul_right_cancel₀ (sub_ne_zero.mpr hq))
      rw [Fin.sum_univ_eq_sum_range,geom_sum_mul,hPow,sub_self,zero_mul]
    let c:=Complex.exp (-(Complex.I*(2*Real.pi:ℂ)*
      ((a.val:ℂ)-(b.val:ℂ))*(((L-1)/2:ℕ):ℂ)/(L:ℂ)))
    have he (r:Fin L):actualAliasSlotPhase432 L a b r=c*q^r.val:=by
      unfold actualAliasSlotPhase432
      rw [c,q,←Complex.exp_nat_mul,←Complex.exp_add]
      congr 1
      ring
    simp_rw [he,←Finset.mul_sum,hsum,mul_zero]

def actualAliasPhysicalPhase432 (L:ℕ)(p:HistMomentum)(l r:HistAlias L):ℂ :=
  Complex.exp (Complex.I*∑i:Fin 4,histAliasMomentum L p l i*
    ((r i).val-(((L-1)/2:ℕ):ℂ)))

theorem actualAliasPhysicalPhasePair432 (L:ℕ)(p:HistMomentum)(a b r:HistAlias L):
    actualAliasPhysicalPhase432 L p a r*(actualAliasPhysicalPhase432 L p b r)⁻¹=
      ∏i:Fin 4,actualAliasSlotPhase432 L (a i) (b i) (r i):=by
  unfold actualAliasPhysicalPhase432 actualAliasSlotPhase432
  rw [←Complex.exp_neg,←Complex.exp_add,←Complex.exp_sum]
  congr 1
  simp only [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold histAliasMomentum
  ring

theorem actualAliasPhysicalOrthogonality432 (L:ℕ)(hL:0<L)(p:HistMomentum)
    (a b:HistAlias L):
    (∑r:HistAlias L,actualAliasPhysicalPhase432 L p a r*
      (actualAliasPhysicalPhase432 L p b r)⁻¹)=
      if a=b then (L:ℂ)^4 else 0:=by
  simp_rw [actualAliasPhysicalPhasePair432]
  rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset]
  simp_rw [actualAliasSlotPhaseSum432 L hL]
  by_cases hab:a=b
  · subst b; simp
  · rw [if_neg hab]
    have h:∃i,a i≠b i:=by
      by_contra hn
      push_neg at hn
      exact hab (funext hn)
    obtain ⟨i,hi⟩:=h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualAliasPhysicalOrthogonality432
