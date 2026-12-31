import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A continuous scalar with a logarithmic derivative controlled by an
integrable function cannot fall to zero. No lower bound in the interior
and no derivative identity at a putative zero are assumed. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Selection
variable {a b x y d k V : ℝ} {r e : ℝ → ℝ}

structure LogRate (r e : ℝ → ℝ) (a b : ℝ) (k : ℝ) : Prop where
  cont : ContinuousOn r (Icc a b)
  integrable : IntegrableOn e (Ioc a b)
  rate : ∀ x ∈ Ioo a b, 0 < r x → HasDerivAt r (k * e x * r x) x

namespace LogRate
variable (h : LogRate r e a b k)
include h

lemma log_diff (hx : x ∈ Icc a b) (hp : ∀ s ∈ Icc x b, 0 < r s) :
    Real.log (r b) - Real.log (r x) = k * ∫ s in Ioc x b, e s := by
  have hs := Icc_subset_Icc_left (b:=b) hx.1
  have hc : ContinuousOn (fun s => Real.log (r s)) (Icc x b) :=
    (h.cont.mono hs).log (fun s h => (hp s h).ne')
  have hd (s : ℝ) (hu : s ∈ Ioo x b) :
      HasDerivAt (fun y => Real.log (r y)) (k * e s) s := by
    have hm := hp s (Ioo_subset_Icc_self hu)
    have he := (h.rate s ⟨hx.1.trans_lt hu.1,hu.2⟩ hm).log hm.ne'
    rwa [mul_div_cancel_right₀ _ hm.ne'] at he
  have hi : IntervalIntegrable (fun s => k * e s) volume x b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr
      ((h.integrable.mono_set (Ioc_subset_Ioc_left hx.1)).const_mul k)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hc hd hi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hx.2]

lemma lower (hx : x ∈ Icc a b) (hp : ∀ s ∈ Icc x b, 0 < r s) :
    Real.exp (Real.log (r b) - |k| * ∫ s in Ioc a b, |e s|) ≤ r x := by
  have hu : Ioc x b ≤ᵐ[volume] Ioc a b :=
    Eventually.of_forall fun _ hs => Ioc_subset_Ioc_left hx.1 hs
  have hi := setIntegral_mono_set h.integrable.abs (Eventually.of_forall fun s => abs_nonneg _) hu
  have hb : |∫ s in Ioc x b, e s| ≤ ∫ s in Ioc a b, |e s| := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc x b)) e).trans
        (by simpa [Real.norm_eq_abs] using hi)
  have hd := le_abs_self (Real.log (r b) - Real.log (r x))
  rw [h.log_diff hx hp,abs_mul] at hd
  have hm := hd.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg k))
  refine (Real.exp_monotone (show _ ≤ Real.log (r x) by linarith only [hm,h.log_diff hx hp])).trans_eq ?_
  exact Real.exp_log (hp x (left_mem_Icc.mpr hx.2))

theorem positive (hb : 0 < r b) (hx : x ∈ Icc a b) : 0 < r x := by
  by_contra! hn
  let Z := {s | s ∈ Icc a b ∧ r s ≤ 0}
  have hc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le h.cont continuousOn_const) (fun _ hz => hz.1)
  obtain ⟨z,hz,hm⟩ := hc.exists_isGreatest ⟨x,hx,hn⟩
  have hz' : z < b := hz.1.2.lt_of_ne (fun he => (not_lt_of_ge hz.2) (he.symm ▸ hb))
  have hp (s : ℝ) (hs : s ∈ Ioc z b) : 0 < r s :=
    lt_of_not_ge fun hu => (not_le.mpr hs.1) (hm ⟨⟨hz.1.1.trans hs.1.le,hs.2⟩,hu⟩)
  have ht : Tendsto r (𝓝[>] z) (𝓝 (r z)) :=
    (h.cont z hz.1).mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Icc_mem_nhdsGT hz') (Icc_subset_Icc_left hz.1.1))))
  have he : Real.exp (Real.log (r b) - |k| * ∫ s in Ioc a b, |e s|) ≤ r z := by
    apply ge_of_tendsto ht
    filter_upwards [Ioc_mem_nhdsGT hz'] with s hs
    exact h.lower ⟨hz.1.1.trans hs.1.le,hs.2⟩ (fun u hu => hp u ⟨hs.1.trans_le hu.1,hu.2⟩)
  exact (Real.exp_pos _).not_ge (he.trans hz.2)

end LogRate
end ChargeLimit.Selection
