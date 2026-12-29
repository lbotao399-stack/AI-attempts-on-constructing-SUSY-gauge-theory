import XuGap.OriginalShortRelativeNormalization851
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
/-- For the original ordered derivative occurrences index each one by
an independent slot of S (direction values may repeat). The exact
inverse-product recurrence contains all nonempty subsets. The bound
has a fixed-order constant, not any new normalization at each vertex. -/
theorem originalShortInverseJet851 {ι:Type*}[DecidableEq ι]
    (d v:Finset ι→ℝ)(R:ℕ)(M K:ℝ)(hM:0≤M)(hK:1≤K)
    (hBig:2*(2:ℝ)^R*M≤K)(hd:1/2≤d ∅)
    (hD:∀ S:Finset ι,S.card≤R→|d S|≤M)
    (hV:v ∅=(d ∅)⁻¹)
    (hRec:∀ S:Finset ι,S.Nonempty→
      v S=-(d ∅)⁻¹*∑ J∈S.powerset.erase ∅,d J*v (S\J))
    (S:Finset ι)(hS:S.card≤R):
    |v S|≤2*K^S.card:=by
  have hk0:0≤K:=by linarith
  have hp:0<d ∅:=by linarith
  have hInv:|(d ∅)⁻¹|≤2:=by
    rw [abs_of_nonneg (inv_nonneg.mpr hp.le),←one_div]
    exact (div_le_iff₀ hp).2 (by linarith)
  have hb:∀ n≤R,∀ T:Finset ι,T.card≤n→|v T|≤2*K^n:=by
    intro n
    induction n with
    | zero=>
      intro hn T hT
      have he:T=∅:=Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
      simpa [he,hV] using hInv
    | succ n ih=>
      intro hn T hT
      by_cases he:T.Nonempty
      · have hr:n≤R:=by omega
        have ht:T.card≤R:=hT.trans hn
        have hEach:∀ J∈T.powerset.erase ∅,|d J*v (T\J)|≤M*(2*K^n):=by
          intro J hJ
          have hj: J⊆T:=Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ)
          have hne:J.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hJ)
          have hlt:(T\J).card≤n:=by
            have hcard:=Finset.card_sdiff_add_card_eq_card hj
            have hpos:0<J.card:=Finset.card_pos.mpr hne
            omega
          rw [abs_mul]
          exact mul_le_mul (hD J ((Finset.card_le_card hj).trans ht)) (ih hr _ hlt) (abs_nonneg _) hM
        have hCount:(T.powerset.erase ∅).card≤2^R:=by
          have hh: (T.powerset.erase ∅).card≤T.powerset.card:=Finset.card_le_card (Finset.erase_subset _ _)
          rw [Finset.card_powerset] at hh
          exact hh.trans (Nat.pow_le_pow_right (by norm_num) ht)
        have hSum:|∑ J∈T.powerset.erase ∅,d J*v (T\J)|≤(2:ℝ)^R*(M*(2*K^n)):=by
          calc
            _≤∑ J∈T.powerset.erase ∅,|d J*v (T\J)|:=Finset.abs_sum_le_sum_abs _ _
            _≤∑ _J∈T.powerset.erase ∅,M*(2*K^n):=Finset.sum_le_sum hEach
            _≤_:=by
              simp only [Finset.sum_const,nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) (mul_nonneg hM (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)))
        rw [hRec T he,abs_mul,abs_neg]
        calc
          _≤2*((2:ℝ)^R*(M*(2*K^n))):=mul_le_mul hInv hSum (abs_nonneg _) (by norm_num)
          _=2*(2*(2:ℝ)^R*M)*K^n:=by ring
          _≤2*K^(n+1):=by
            rw [pow_succ]
            have hh:2*(2*(2:ℝ)^R*M)*K^n≤2*K*K^n:=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBig (by norm_num)) (pow_nonneg hk0 n)
            linarith [hh]
      · have hz:T=∅:=Finset.not_nonempty_iff_eq_empty.mp he
        rw [hz,hV]
        have hh:1≤K^(n+1):=one_le_pow₀ hK
        exact hInv.trans (by linarith)
  exact hb S.card hS S le_rfl
#print axioms originalShortInverseJet851
end
end XuGap.NativeSchwartz
