import WordDensity
import ChargeWordLimit

/-! The conjugate supercurrent obeys the same graded locality law.
Only for compact words do we deduce that both charges land in the domain. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory} {h : ℕ → 𝓢(Space,ℂ)}

namespace IsChargeSequence

theorem real_profile (hh : IsChargeSequence h) (R : ℕ) (x : Space) :
    h R x = star (h R x) := by
  obtain ⟨_,_,_,_,_,_,he⟩ := hh
  simp [he,← starRingEnd_apply]

end IsChargeSequence

namespace IsChargeSequence

theorem conjugate_self (hh : IsChargeSequence h) (R : ℕ) :
    chargeConjugateProfile (h R) = h R := by
  ext x
  exact (hh.real_profile R x).symm

end IsChargeSequence

namespace IsWightman
variable (hw : IsWightman T)
include hw

theorem conjugateCurrent_local (z y : ℂ) (μ α : Fin 4)
    (f : 𝓢(Space,ℂ)) (l : Field) (g : 𝓢(Space,ℂ))
    (hs : ∀ x ∈ tsupport f, ∀ u ∈ tsupport g, lorentzForm (x-u) (x-u) < 0) (ψ : T.domain) :
    T.conjugateCurrent z y μ α f (T.field l g ψ) =
      chargeFieldSign l • T.field l g (T.conjugateCurrent z y μ α f ψ) := by
  simp only [QuantumTheory.conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun β _ => ?_
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_comm (chargeFieldSign l)]
  congr 1
  cases m with
  | bilinear u => simp [conjugation]
  | strength r s a =>
    have he : T.field (.strength r s a) f (T.field l g ψ) =
        chargeFieldSign l • T.field l g (T.field (.strength r s a) f ψ) := by
      have hh := hw.local_ (.strength r s a) l f g hs ψ
      cases l <;> simpa [chargeFieldSign,Field.fermionic] using hh
    rw [he,smul_comm]

theorem conjugateCurrent_sub (z y : ℂ) (μ α : Fin 4)
    (f g : 𝓢(Space,ℂ)) (ψ : T.domain) :
    T.conjugateCurrent z y μ α (f-g) ψ =
      T.conjugateCurrent z y μ α f ψ - T.conjugateCurrent z y μ α g ψ := by
  have hs (l : Field) : T.field l (f-g) ψ = T.field l f ψ - T.field l g ψ := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using hw.linear l (-1) g f ψ
  simp only [QuantumTheory.conjugateCurrent,LinearMap.sum_apply,LinearMap.smul_apply,
    hs,smul_sub,Finset.sum_sub_distrib]

theorem conjugate_word_shell (hh : IsChargeSequence h)
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ S ≥ N, ∀ z y μ α (ψ : T.domain),
      T.conjugateCurrent z y μ α (h R - h S) (T.word w ψ) =
        chargeWordSign w • T.word w (T.conjugateCurrent z y μ α (h R - h S) ψ) := by
  induction w with
  | nil =>
    refine ⟨0,fun R _ S _ z y μ α ψ => ?_⟩
    simp only [QuantumTheory.word,List.foldr_nil,chargeWordSign,one_smul]
  | cons p w ih =>
    obtain ⟨l,g⟩ := p
    obtain ⟨M,hM⟩ := hh.spacelike_difference hh rfl (hc (l,g) (by simp))
    obtain ⟨N,hN⟩ := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    refine ⟨max M N,fun R hR S hS z y μ α ψ => ?_⟩
    obtain ⟨hRM,hRN⟩ := max_le_iff.mp hR
    obtain ⟨hSM,hSN⟩ := max_le_iff.mp hS
    have he (v : T.domain) : T.word ((l,g)::w) v = T.field l g (T.word w v) := rfl
    rw [he,he,chargeWordSign]
    rw [hw.conjugateCurrent_local _ _ _ _ _ _ _ (hM R hRM S hSM),hN R hRN S hSN,map_smul,mul_smul]

theorem conjugate_word_limit (hh : IsChargeSequence h)
    (z y : ℂ) (μ α : Fin 4) (Ω : T.domain)
    (hv : ∀ ψ : T.domain, Tendsto
      (fun R => ⟪(ψ:T.H),T.conjugateCurrent z y μ α (h R) Ω⟫_ℂ) atTop (𝓝 0))
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    ∃ d : T.domain, ∀ ψ : T.domain,
      Tendsto (fun R => ⟪(ψ:T.H), T.conjugateCurrent z y μ α (h R) (T.word w Ω)⟫_ℂ) atTop
        (𝓝 ⟪(ψ:T.H),(d:T.H)⟫_ℂ) := by
  obtain ⟨N,hN⟩ := hw.conjugate_word_shell hh w hc
  let d := T.conjugateCurrent z y μ α (h N) (T.word w Ω) -
    chargeWordSign w • T.word w (T.conjugateCurrent z y μ α (h N) Ω)
  refine ⟨d,fun ψ => ?_⟩
  have ht := hw.word_weak_zero (fun R => T.conjugateCurrent z y μ α (h R) Ω) hv w ψ
  have H := (ht.const_mul (chargeWordSign w)).const_add ⟪(ψ:T.H),(d:T.H)⟫_ℂ
  rw [mul_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop N] with R hR
  have he := hN R hR N le_rfl z y μ α Ω
  have hwsub (v u : T.domain) : T.word w (v-u) = T.word w v - T.word w u := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using T.word_linear w (-1) u v
  rw [hw.conjugateCurrent_sub,hw.conjugateCurrent_sub,hwsub,smul_sub] at he
  have hc' := sub_eq_iff_eq_add.mp (sub_eq_sub_iff_sub_eq_sub.mp he)
  rw [hc',Submodule.coe_add,Submodule.coe_smul_of_tower,inner_add_right,inner_smul_right]

end IsWightman
end
end Paper
