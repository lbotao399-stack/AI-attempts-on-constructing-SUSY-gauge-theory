import ChargeTimeProfile
import ChargeCoreProfile

/-! # Eventual vanishing of all spatial derivative brackets
The time profile in this lemma need not be normalized and may have
zero integral. Only normalized profiles enter the localization argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper
open Filter LineDeriv MeasureTheory
open scoped Topology SchwartzMap ContDiff
noncomputable section
variable {T : QuantumTheory}
local notation "Word" => List (Field × 𝓢(Space,ℂ))

private def chargeWordMap (T : QuantumTheory) (w : Word) : T.domain →ₗ[ℂ] T.domain where
  toFun x := T.word w x
  map_add' x y := by simpa using T.word_linear w 1 x y
  map_smul' z x := by
    have h0 : T.word w 0 = 0 := by
      have he := T.word_linear w 1 0 0
      rw [one_smul,add_zero,one_smul] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    simpa [h0] using T.word_linear w z x 0

namespace IsWightman
variable (hw : IsWightman T) (z y : ℂ) (α : Fin 4) (w : Word) (ψ : T.domain)

/-- Smearing the graded commutator is linear in its spacetime argument. -/
def chargeBracket (μ : Fin 4) : 𝓢(Space,ℂ) →ₗ[ℂ] T.domain :=
  hw.currentVacuumMap z y μ α (T.word w ψ) -
    chargeWordSign w • (chargeWordMap T w).comp (hw.currentVacuumMap z y μ α ψ)

theorem chargeBracket_apply (μ : Fin 4) (f : 𝓢(Space,ℂ)) :
    hw.chargeBracket z y α w ψ μ f =
      T.supercurrent z y μ α f (T.word w ψ) -
        chargeWordSign w • T.word w (T.supercurrent z y μ α f ψ) := by
  simp only [chargeBracket,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    currentVacuumMap_apply]
  rfl

theorem bracket_spatial_normalized (hc : ∀ p ∈ w, HasCompactSupport p.2)
    {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h) (i : Fin 3) :
    ∀ᶠ R in atTop, hw.chargeBracket z y α w ψ i.castSucc
      (∂_{EuclideanSpace.single i.castSucc (1:ℝ)} (h R)) = 0 := by
  obtain ⟨N,hN⟩ := hw.charge_word_stabilizes (hh.augment i) hh (chargeAugment_test hh i) w hc
  filter_upwards [eventually_ge_atTop N] with R hR
  let L := hw.chargeBracket z y α w ψ i.castSucc
  have he : L (chargeAugment h i R) = L (h R) := by
    unfold L
    rw [chargeBracket_apply,chargeBracket_apply]
    exact hN R hR R hR z y i.castSucc α ψ
  rw [chargeAugment,map_add,L.map_smul_of_tower,add_eq_left] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

theorem bracket_spatial (hc : ∀ q ∈ w, HasCompactSupport q.2)
    {p : ℝ → ℝ} (hp : HasCompactSupport p) (hdp : ContDiff ℝ ∞ p)
    {t : ℝ → ℝ} (ht : HasCompactSupport t) (hdt : ContDiff ℝ ∞ t)
    (ht1 : ∫ τ, t τ = 1) (i : Fin 3) :
    ∀ᶠ R in atTop, hw.chargeBracket z y α w ψ i.castSucc
      (∂_{EuclideanSpace.single i.castSucc (1:ℝ)} (temporalCut p hp hdp R)) = 0 := by
  let c : ℝ := 1 - ∫ τ, p τ
  let q := p + c • t
  have hq : HasCompactSupport q := hp.add (ht.smul_left (f:=fun _ => c))
  have hdq : ContDiff ℝ ∞ q := hdp.add (contDiff_const.smul hdt)
  have hq1 : ∫ τ, q τ = 1 := by
    have hpi := hdp.continuous.integrable_of_hasCompactSupport hp (μ:=volume)
    have hti := hdt.continuous.integrable_of_hasCompactSupport ht (μ:=volume)
    unfold q
    simp only [Pi.add_apply,Pi.smul_apply]
    rw [integral_add hpi (hti.fun_smul c),integral_smul,ht1,smul_eq_mul,mul_one]
    unfold c
    ring
  have he (R : ℕ) : temporalCut q hq hdq R =
      temporalCut p hp hdp R + c • temporalCut t ht hdt R := by
    apply SchwartzMap.ext
    intro x
    simp [temporalCut_apply,chargeProfile,q,Complex.real_smul]
    ring
  have hq' := hw.bracket_spatial_normalized z y α w ψ hc
    (temporalCut_isChargeSequence hq hdq hq1) i
  have ht' := hw.bracket_spatial_normalized z y α w ψ hc
    (temporalCut_isChargeSequence ht hdt ht1) i
  filter_upwards [hq',ht'] with R hR hR'
  rw [he,lineDerivOp_add,lineDerivOp_smul,map_add,
    (hw.chargeBracket z y α w ψ i.castSucc).map_smul_of_tower,hR',smul_zero,add_zero] at hR
  exact hR

end IsWightman
end
end Paper
