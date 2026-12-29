import XuGap.OriginalShortRelativeInverseJet851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {ι:Type*}[DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
def originalShortJetProduct851 (u:Finset ι→ℝ)(v:Finset ι→E)(S:Finset ι):E:=
  ∑ J∈S.powerset,u J•v (S\J)
/-- Mixed occurrence-slot product, counting every allowed subset once.
Repeated derivative directions remain distinct slots. -/
theorem originalShortJetProductBound851 (u:Finset ι→ℝ)(v:Finset ι→E)
    (R:ℕ)(a b:ℝ)(ha:0≤a)(hb:0≤b)
    (hu:∀ S:Finset ι,S.card≤R→|u S|≤a)
    (hv:∀ S:Finset ι,S.card≤R→‖v S‖≤b)
    (S:Finset ι)(hS:S.card≤R):
    ‖originalShortJetProduct851 u v S‖≤(2:ℝ)^R*(a*b):=by
  unfold originalShortJetProduct851
  have hEach:∀ J∈S.powerset,‖u J•v (S\J)‖≤a*b:=by
    intro J hJ
    have hj:J⊆S:=Finset.mem_powerset.mp hJ
    have hs:(S\J)⊆S:=Finset.sdiff_subset
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hu _ ((Finset.card_le_card hj).trans hS)) (hv _ ((Finset.card_le_card hs).trans hS)) (norm_nonneg _) ha
  calc
    _≤∑ J∈S.powerset,‖u J•v (S\J)‖:=norm_sum_le _ _
    _≤∑ _J∈S.powerset,a*b:=Finset.sum_le_sum hEach
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hS) (mul_nonneg ha hb)
/-- Quotient difference on the same scalar denominator, using exact
jet identity A/d−B = d⁻¹(A−B−(d−1)B). All orders keep one actual
weak error. The source derivatives themselves are supplied by the
original complete normalized read list, not new probability laws. -/
theorem originalShortRelativeQuotientJet851
    (d v:Finset ι→ℝ)(A B:Finset ι→E)
    (R:ℕ)(M K ε0 εF b:ℝ)(hM:0≤M)(hK:1≤K)(hBig:2*(2:ℝ)^R*M≤K)
    (hd:1/2≤d ∅)(hD:∀ S:Finset ι,S.card≤R→|d S|≤M)
    (hV:v ∅=(d ∅)⁻¹)
    (hRec:∀ S:Finset ι,S.Nonempty→v S=-(d ∅)⁻¹*∑ J∈S.powerset.erase ∅,d J*v (S\J))
    (hε0:0≤ε0)(hεF:0≤εF)(hb:0≤b)
    (hδ:∀ S:Finset ι,S.card≤R→|d S-(if S=∅ then 1 else 0)|≤ε0)
    (hAB:∀ S:Finset ι,S.card≤R→‖A S-B S‖≤εF)
    (hB:∀ S:Finset ι,S.card≤R→‖B S‖≤b)
    (S:Finset ι)(hS:S.card≤R):
    ‖originalShortJetProduct851 v
      (fun T=>A T-B T-originalShortJetProduct851 (fun J=>d J-(if J=∅ then 1 else 0)) B T) S‖≤
    (2:ℝ)^R*((2*K^R)*(εF+(2:ℝ)^R*(ε0*b))):=by
  have hv:∀ T:Finset ι,T.card≤R→|v T|≤2*K^R:=by
    intro T ht
    exact (originalShortInverseJet851 d v R M K hM hK hBig hd hD hV hRec T ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK ht) (by norm_num))
  have he:∀ T:Finset ι,T.card≤R→
      ‖A T-B T-originalShortJetProduct851 (fun J=>d J-(if J=∅ then 1 else 0)) B T‖≤
        εF+(2:ℝ)^R*(ε0*b):=by
    intro T ht
    exact (norm_sub_le _ _).trans
      (add_le_add (hAB T ht) (originalShortJetProductBound851 _ B R ε0 b hε0 hb hδ hB T ht))
  exact originalShortJetProductBound851 _ _ R _ _
      (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))
      (add_nonneg hεF (mul_nonneg (by positivity) (mul_nonneg hε0 hb))) hv he S hS
#print axioms originalShortJetProductBound851
#print axioms originalShortRelativeQuotientJet851
end
end XuGap.NativeSchwartz
