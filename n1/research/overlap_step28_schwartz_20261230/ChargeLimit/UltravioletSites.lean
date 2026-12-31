import ChargeLimit.UltravioletRead

/-! The large readings will occur on opposite sides of the reflection
plane, at distance comparable with the physical scale. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

structure Separated (b B r : ℝ) (y : Points 2) : Prop where
  later : b*r ≤ y 0 3
  earlier : y 1 3 ≤ -(b*r)
  left : ‖y 0‖ ≤ B*r
  right : ‖y 1‖ ≤ B*r

lemma separated_profile (hg : Before g) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ {r : ℝ}, 0 < r → ∀ y : Points 2,
      profile g (r⁻¹ • y) ≠ 0 → Separated b B r y := by
  by_cases hh : ∀ x, g x = 0
  · refine ⟨1,1,one_pos,one_pos,?_⟩
    intro r hr y hy
    exact (hy (by rw [profile_apply,hh,mul_zero])).elim
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hn : (tsupport g).Nonempty := ⟨x,subset_tsupport g hx⟩
  obtain ⟨z,hz,ht⟩ := hg.compact.isCompact.exists_isMaxOn hn
    (show ContinuousOn (fun w : X => w 3) (tsupport g) by fun_prop)
  obtain ⟨M,hm⟩ := hg.compact.isCompact.isBounded.exists_norm_le
  refine ⟨-z 3,|M|+1,neg_pos.mpr (hg.time z hz),by positivity,?_⟩
  intro r hr y hy
  rw [profile_apply,mul_ne_zero_iff] at hy
  have h0 := reflect_support (subset_tsupport _ hy.1)
  have h1 := subset_tsupport _ hy.2
  have he (v : X) (hv : v ∈ tsupport g) : ‖v‖ ≤ |M|+1 :=
    (hm v hv).trans (by linarith [le_abs_self M])
  have ht0 : theta ((r⁻¹ • y) 0) 3 ≤ z 3 := ht h0
  have ht1 : ((r⁻¹ • y) 1) 3 ≤ z 3 := ht h1
  have hs0 := he _ h0
  have hs1 := he _ h1
  simp only [theta_time,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul] at ht0 ht1
  simp only [theta.norm_map,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos hr] at hs0 hs1
  refine ⟨?_,?_,(inv_mul_le_iff₀ hr).mp hs0 |>.trans_eq (mul_comm _ _),
    (inv_mul_le_iff₀ hr).mp hs1 |>.trans_eq (mul_comm _ _)⟩
  · exact (mul_comm _ _).le.trans ((le_inv_mul_iff₀ hr).mp (by linarith))
  rw [neg_mul,neg_neg,mul_comm]
  exact (inv_mul_le_iff₀ hr).mp ht1

end ChargeLimit.Ultraviolet
