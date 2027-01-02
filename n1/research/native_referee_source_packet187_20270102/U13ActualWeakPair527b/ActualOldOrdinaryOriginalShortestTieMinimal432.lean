import ActualOldOrdinaryOriginalShortestTieDigits432
noncomputable section
namespace Step17Source.Occupied.Marked
variable {N:ℕ}[NeZero N]
set_option maxHeartbeats 400000

theorem actualOldOrdinaryShortestTieMinimal432 (r:ZMod N)(d z:ℤ)
    (hd:d∈actualOldOrdinaryShortestTieDigits432 r)(hz:(z:ZMod N)=r): |d| ≤ |z| := by
  obtain ⟨hc,hl,hu⟩:=actualOldOrdinaryShortestTieMember432 r d hd
  by_contra hn
  have hlt : |z| < |d| :=lt_of_not_ge hn
  have h2 : 2 * |d| ≤ (N:ℤ) := by
    by_cases h0:0≤d
    · rw [abs_of_nonneg h0];exact hu
    · rw [abs_of_neg (lt_of_not_ge h0)];omega
  have habs : |z-d| < (N:ℤ) := (by simpa [sub_eq_add_neg,abs_neg] using abs_add_le z (-d) : |z-d|≤|z|+|d|).trans_lt (by omega)
  have hhigh:z-d<(N:ℤ):=(le_abs_self (z-d)).trans_lt habs
  have hz0:((z-d:ℤ):ZMod N)=0:=by rw [Int.cast_sub,hz,hc,sub_self]
  have hdiv:(N:ℤ)∣z-d:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz0
  have hnat:(z-d).natAbs<(N:ℤ).natAbs:=by
    by_cases h0:0≤z-d
    · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt h0 hhigh
    · have hneg:0≤-(z-d):=by omega
      have hlt':-(z-d)<(N:ℤ):=by have h:=neg_abs_le (z-d);omega
      simpa only [Int.natAbs_neg] using Int.natAbs_lt_natAbs_of_nonneg_of_lt hneg hlt'
  have he:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv hnat
  have hdz:z=d:=sub_eq_zero.mp he
  rw [hdz] at hlt
  exact (lt_irrefl _ hlt)

theorem actualOldOrdinaryShortestDigitAdvanceWind432 (hN:1<N)(r:ZMod N)(b:Bool):
    let d:=actualOldOrdinaryShortestDigit432 r b
    let e:=actualOldOrdinaryShortestDigit432 (r+1) b
    d+1-e=0 ∨ d+1-e=(N:ℤ):=by
  intro d e
  obtain ⟨hd,hdl,hdu⟩:=actualOldOrdinaryShortestTieMember432 r d (actualOldOrdinaryShortestDigitMember432 r b)
  obtain ⟨he,hel,heu⟩:=actualOldOrdinaryShortestTieMember432 (r+1) e (actualOldOrdinaryShortestDigitMember432 (r+1) b)
  have hc:((d+1-e:ℤ):ZMod N)=0:=by simp [Int.cast_sub,Int.cast_add,hd,he]
  have hdvd:(N:ℤ)∣(d+1-e):=by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hc
  obtain ⟨k,hk⟩:=hdvd
  have hnr:(1:ℤ)<(N:ℤ):=by exact_mod_cast hN
  have hlo:(1:ℤ)-(N:ℤ)≤d+1-e:=by omega
  have hhi:d+1-e≤(N:ℤ)+1:=by omega
  have hkl:0≤k:=by
    by_contra h
    have hh: (N:ℤ)*k≤(N:ℤ)*(-1):=mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hku:k≤1:=by
    by_contra h
    have hh:(N:ℤ)*2≤(N:ℤ)*k:=mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  rcases (show k=0 ∨ k=1 by omega) with h|h
  · left;rw [hk,h,mul_zero]
  · right;rw [hk,h,mul_one]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestTieMinimal432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestDigitAdvanceWind432
