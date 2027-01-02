import ChargeSpatialFlux

/-! # Exact stabilization for independent time and spatial profiles

The conservation hypothesis is the component of Paper.Supersymmetry.conserved
for the spinor in question. No charge operator is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Paper
open Filter LineDeriv MeasureTheory
open scoped Topology SchwartzMap ContDiff
noncomputable section
variable {T : QuantumTheory}
local notation "Word" => List (Field × 𝓢(Space,ℂ))
local notation "Test" => 𝓢(Space,ℂ)

namespace IsWightman
variable (hw : IsWightman T) (z y : ℂ) (α : Fin 4)
variable (hcons : ∀ (f : Test) (df : Fin 4 → Test),
    (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
    ∑ μ, T.supercurrent z y μ α (df μ) = 0)
include hw hcons

theorem chargeBracket_conserved (w : Word) (ψ : T.domain) (f : Test) :
    ∑ μ : Fin 4, hw.chargeBracket z y α w ψ μ
      (∂_{EuclideanSpace.single μ (1:ℝ)} f) = 0 := by
  let J (μ : Fin 4) := T.supercurrent z y μ α (∂_{EuclideanSpace.single μ (1:ℝ)} f)
  have he (x : T.domain) : ∑ μ, J μ x = 0 := by
    have hJ : ∑ μ, J μ = 0 := hcons f _ fun μ x => SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
    rw [← LinearMap.sum_apply,hJ,LinearMap.zero_apply]
  have hs (s : Finset (Fin 4)) : T.word w (∑ μ ∈ s, J μ ψ) = ∑ μ ∈ s, T.word w (J μ ψ) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := T.word_linear w 1 0 0
      rw [one_smul,add_zero,one_smul] at h
      rw [Finset.sum_empty,Finset.sum_empty]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | @insert μ s hμ ih =>
      rw [Finset.sum_insert hμ,Finset.sum_insert hμ,← ih]
      simpa only [one_smul] using T.word_linear w 1 (J μ ψ) (∑ ν ∈ s, J ν ψ)
  simp only [chargeBracket_apply,Finset.sum_sub_distrib,← Finset.smul_sum]
  change (∑ μ, J μ (T.word w ψ)) - chargeWordSign w • (∑ μ, T.word w (J μ ψ)) = 0
  rw [← hs,he,he]
  have h := T.word_linear w 1 0 0
  rw [one_smul,add_zero,one_smul] at h
  rw [show T.word w 0 = 0 from add_left_cancel (h.symm.trans (add_zero _).symm),smul_zero,sub_zero]

theorem chargeBracket_time (w : Word) (hc : ∀ q ∈ w, HasCompactSupport q.2) (ψ : T.domain)
    {t u : ℝ → ℝ} (ht : HasCompactSupport t) (hdt : ContDiff ℝ ∞ t)
    (hu : HasCompactSupport u) (hdu : ContDiff ℝ ∞ u)
    (ht1 : ∫ τ, t τ = 1) (hu1 : ∫ τ, u τ = 1) :
    ∀ᶠ R in atTop, hw.chargeBracket z y α w ψ 3 (temporalCut t ht hdt R) =
      hw.chargeBracket z y α w ψ 3 (temporalCut u hu hdu R) := by
  obtain ⟨p,hp,hdp,hd⟩ := charge_time_primitive ht hu hdt hdu (ht1.trans hu1.symm)
  filter_upwards [eventually_all.mpr
    (hw.bracket_spatial z y α w ψ hc hp hdp ht hdt ht1)] with R hR
  have H := hw.chargeBracket_conserved z y α hcons w ψ (temporalCut p hp hdp R)
  rw [Fin.sum_univ_castSucc,Finset.sum_eq_zero (fun i _ => hR i),zero_add,
    show Fin.last 3 = (3:Fin 4) from rfl,temporalCut_deriv hp hdp ht hdt hu hdu hd,map_sub] at H
  exact sub_eq_zero.mp H

/-- For any two admissible time profiles and any two admissible real
spatial cutoffs, the operator graded commutators eventually agree. -/
theorem charge_word_stabilizes_conserved {h g : ℕ → Test}
    (hh : IsChargeSequence h) (hg : IsChargeSequence g)
    (w : Word) (hc : ∀ p ∈ w, HasCompactSupport p.2) (ψ : T.domain) :
    ∀ᶠ R in atTop, T.supercurrent z y 3 α (h R) (T.word w ψ) -
      chargeWordSign w • T.word w (T.supercurrent z y 3 α (h R) ψ) =
      T.supercurrent z y 3 α (g R) (T.word w ψ) -
      chargeWordSign w • T.word w (T.supercurrent z y 3 α (g R) ψ) := by
  obtain ⟨_,ht,ht1,_⟩ := hh.profiles
  obtain ⟨_,hu,hu1,_⟩ := hg.profiles
  have hdt := chargeTimeTest_smooth h
  have hdu := chargeTimeTest_smooth g
  obtain ⟨M,hM⟩ := hw.charge_word_stabilizes hh
    (temporalCut_isChargeSequence ht hdt ht1) (temporalCut_test ht hdt).symm w hc
  obtain ⟨N,hN⟩ := hw.charge_word_stabilizes hg
    (temporalCut_isChargeSequence hu hdu hu1) (temporalCut_test hu hdu).symm w hc
  filter_upwards [hw.chargeBracket_time z y α hcons w hc ψ ht hdt hu hdu ht1 hu1,
    eventually_ge_atTop M,eventually_ge_atTop N] with R hR hRM hRN
  rw [chargeBracket_apply,chargeBracket_apply] at hR
  exact (hM R hRM R hRM z y 3 α ψ).trans (hR.trans (hN R hRN R hRN z y 3 α ψ).symm)

end IsWightman
end
end Paper
