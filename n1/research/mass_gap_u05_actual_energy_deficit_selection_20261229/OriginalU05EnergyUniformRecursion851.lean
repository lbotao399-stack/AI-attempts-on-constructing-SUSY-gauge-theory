import XuGap.OriginalU05EnergyL1Source851
import XuGap.OriginalU05EnergyNegativeUniform851

/-! Original Eq17 across adjacent cutoff shifts l→l+1.
 Take sup only after actual finite-stride uniform bounds. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz
variable (u:ℕ→ℕ→ℝ) (E:ℕ→ℝ) (k:ℕ) (hk:0<k)
 {ρ C:ℝ} (hρ:0≤ρ) (hρ':ρ<1)
 (hu:∀ i l,0≤u i l)
 (hBase:∀ i<k,∃ B:ℝ,∀ l,u i l≤B)
 (hRec:∀ i l,u (i+k) l≤ρ*(u i (l+1)+C*E i))
 (hE:Tendsto E atTop (𝓝 0))

include hk hρ hBase hRec in
theorem originalU05EnergyUniform_finite851 (i:ℕ):BddAbove (range (u i)):=by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi:i<k
    · obtain ⟨B,hB⟩:=hBase i hi
      exact ⟨B,by rintro _ ⟨l,rfl⟩;exact hB l⟩
    · have hsmall : i-k < i :=Nat.sub_lt (by omega) hk
      obtain ⟨B,hB⟩:=ih (i-k) hsmall
      refine ⟨ρ*(B+C*E (i-k)),?_⟩
      rintro y ⟨l,rfl⟩
      have hrec:=hRec (i-k) l
      rw [Nat.sub_add_cancel (by omega)] at hrec
      exact hrec.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hB ⟨l+1,rfl⟩) _) hρ)

include hk hρ hBase hRec in
theorem originalU05EnergyUniform_recur851 (i:ℕ):
    sSup (range (u (i+k)))≤ρ*(sSup (range (u i))+C*E i):=by
  apply csSup_le (range_nonempty _)
  rintro y ⟨l,rfl⟩
  exact (hRec i l).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (le_csSup (originalU05EnergyUniform_finite851 u E k hk hρ hBase hRec i) ⟨l+1,rfl⟩) _) hρ)

include hk hρ hρ' hu hBase hRec hE in
theorem originalU05EnergyUniform_tendsto851:
    Tendsto (fun i=>sSup (range (u i))) atTop (𝓝 0):=by
  refine originalU05Energy_recursion_tendsto851 _ E k hk (C:=C) hρ hρ' ?_ ?_ hE
  · intro i
    exact (hu i 0).trans (le_csSup (originalU05EnergyUniform_finite851 u E k hk hρ hBase hRec i) ⟨0,rfl⟩)
  · exact originalU05EnergyUniform_recur851 u E k hk hρ hBase hRec

#print axioms XuGap.NativeSchwartz.originalU05EnergyUniform_finite851
#print axioms XuGap.NativeSchwartz.originalU05EnergyUniform_recur851
#print axioms XuGap.NativeSchwartz.originalU05EnergyUniform_tendsto851
end XuGap.NativeSchwartz
