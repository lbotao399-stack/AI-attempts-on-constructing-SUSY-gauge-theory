import OriginalActualStoredFaceSelectorPrice851

/-! Actual localized selector witnesses remain in their original owner.
The original physical H2 range proof supplies that closure; this finite
proof counts only the actual assigned strong rows, never the global sum
for every component. -/
namespace XuGap.ActualOwnerFailedSelector851
open ActualFailedSelectorWitnessPrice851
open scoped BigOperators
noncomputable section
variable {F:Type} [Fintype F] [DecidableEq F]

theorem ownerFailedCountWeighted (A:Finset F) (t rsel C:ℝ)(ht:0<t)(hs:0<rsel)(hC:0≤C)
    (d:F→F→ℝ)(r:F→ℝ)
    (hOwner:∀ p∈failed t rsel d r, p∈A→∃ z∈strong t r,z∈A ∧ p∈ball d z (rsel*Real.log (r z/t)))
    (hBall:∀ z R,0≤R→((ball d z R).card:ℝ)≤C*(1+R)^4):
    (((failed t rsel d r)∩A).card:ℝ)≤
      256*C*(max 1 rsel)^4*(∑ z∈(strong t r)∩A,r z/t):=by
  classical
  let S:=strong t r∩A
  let B:=fun z:F=>ball d z (rsel*Real.log (r z/t))
  have hsub:failed t rsel d r∩A⊆S.biUnion B:=by
    intro p hp
    have hp' := Finset.mem_inter.mp hp
    obtain ⟨z,hz,hA,hb⟩:=hOwner p hp'.1 hp'.2
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_inter.mpr ⟨hz,hA⟩,hb⟩
  have hcount:(((failed t rsel d r)∩A).card:ℝ)≤∑ z∈S,((B z).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcount.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hz':t<r z:=(Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
  have hx:1≤r z/t:=(le_div_iff₀ ht).2 (by simpa using hz'.le)
  have hl:0≤Real.log (r z/t):=Real.log_nonneg hx
  have hR:0≤rsel*Real.log (r z/t):=mul_nonneg hs.le hl
  have hm:0≤max 1 rsel:=le_trans (by norm_num) (le_max_left _ _)
  have h1:1+rsel*Real.log (r z/t)≤(max 1 rsel)*(1+Real.log (r z/t)):=by
    have h2:=mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) rsel) hl
    have h3:1≤max 1 rsel:=le_max_left _ _
    nlinarith only [h2,h3]
  have hpow:=pow_le_pow_left₀ (show 0≤1+rsel*Real.log (r z/t) by linarith only [hR]) h1 4
  have h4:=one_log_four_le (r z/t) hx
  calc
    _ ≤ C*(1+rsel*Real.log (r z/t))^4:=hBall z _ hR
    _ ≤ C*((max 1 rsel)*(1+Real.log (r z/t)))^4:=mul_le_mul_of_nonneg_left hpow hC
    _ = (C*(max 1 rsel)^4)*(1+Real.log (r z/t))^4:=by ring
    _ ≤ (C*(max 1 rsel)^4)*(256*(r z/t)):=mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ :=by ring


end
end XuGap.ActualOwnerFailedSelector851
#print axioms XuGap.ActualOwnerFailedSelector851.ownerFailedCountWeighted
