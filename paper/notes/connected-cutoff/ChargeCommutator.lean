import ChargeLocalization

/-! # Exact stabilization of the local graded commutator

For every finite product of compactly supported smears the difference
of two sufficiently large spatial charge truncations graded-commutes
with the entire word. The two time profiles must agree.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper
open scoped SchwartzMap
noncomputable section
open Classical in
def chargeFieldSign (l : Field) : ℂ := if l.fermionic then -1 else 1

def chargeWordSign : List (Field × 𝓢(Space,ℂ)) → ℂ
  | [] => 1
  | (l,_)::w => chargeFieldSign l * chargeWordSign w

variable {T : QuantumTheory}

namespace IsWightman

theorem supercurrent_sub (hw : IsWightman T) (z y : ℂ) (μ α : Fin 4)
    (f g : 𝓢(Space,ℂ)) (ψ : T.domain) :
    T.supercurrent z y μ α (f-g) ψ = T.supercurrent z y μ α f ψ - T.supercurrent z y μ α g ψ := by
  have hs (l : Field) :
      T.field l (f-g) ψ = T.field l f ψ - T.field l g ψ := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using hw.linear l (-1) g f ψ
  simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,hs,smul_sub,Finset.sum_sub_distrib]

end IsWightman

namespace IsWightman

theorem supercurrent_local (hw : IsWightman T) (z y : ℂ) (μ α : Fin 4)
    (f : 𝓢(Space,ℂ)) (l : Field) (g : 𝓢(Space,ℂ))
    (hs : ∀ x ∈ tsupport f, ∀ u ∈ tsupport g, lorentzForm (x-u) (x-u) < 0) (ψ : T.domain) :
    T.supercurrent z y μ α f (T.field l g ψ) =
      chargeFieldSign l • T.field l g (T.supercurrent z y μ α f ψ) := by
  have he (i j β : Fin 4) : T.field (.strength i j β) f (T.field l g ψ) =
      chargeFieldSign l • T.field l g (T.field (.strength i j β) f ψ) := by
    have h := hw.local_ (.strength i j β) l f g hs ψ
    cases l <;> simpa [chargeFieldSign,Field.fermionic] using h
  simp only [QuantumTheory.supercurrent,LinearMap.sum_apply,LinearMap.smul_apply,he,map_sum,map_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro β _
  exact smul_comm _ _ _

end IsWightman

variable {h h' : ℕ → 𝓢(Space,ℂ)}

namespace IsWightman

/-- One radius works simultaneously for all current coefficients,
components, domain vectors and both spatial cutoffs. -/
theorem charge_word_shell (hw : IsWightman T)
    (hh : IsChargeSequence h) (hh' : IsChargeSequence h') (ht : chargeTimeTest h = chargeTimeTest h')
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ S ≥ N, ∀ z y μ α (ψ : T.domain),
      T.supercurrent z y μ α (h R - h' S) (T.word w ψ) =
        chargeWordSign w • T.word w (T.supercurrent z y μ α (h R - h' S) ψ) := by
  induction w with
  | nil =>
    refine ⟨0,fun R _ S _ z y μ α ψ => ?_⟩
    rw [chargeWordSign,one_smul]
    rfl
  | cons p w ih =>
    obtain ⟨l,g⟩ := p
    obtain ⟨M,hM⟩ := hh.spacelike_difference hh' ht (hc (l,g) (by simp))
    obtain ⟨N,hN⟩ := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    refine ⟨max M N,fun R hR S hS z y μ α ψ => ?_⟩
    obtain ⟨hRM,hRN⟩ := max_le_iff.mp hR
    obtain ⟨hSM,hSN⟩ := max_le_iff.mp hS
    change T.supercurrent z y μ α (h R - h' S) (T.field l g (T.word w ψ)) =
      (chargeFieldSign l * chargeWordSign w) •
        T.field l g (T.word w (T.supercurrent z y μ α (h R - h' S) ψ))
    rw [hw.supercurrent_local _ _ _ _ _ _ _ (hM R hRM S hSM),hN R hRN S hSN,map_smul,
      mul_smul]

end IsWightman

private theorem charge_word_sub (w : List (Field × 𝓢(Space,ℂ))) (ψ χ : T.domain) :
    T.word w (ψ-χ) = T.word w ψ - T.word w χ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change T.field p.1 p.2 (T.word w (ψ-χ)) =
      T.field p.1 p.2 (T.word w ψ) - T.field p.1 p.2 (T.word w χ)
    rw [ih,map_sub]

namespace IsWightman

theorem charge_word_stabilizes (hw : IsWightman T)
    (hh : IsChargeSequence h) (hh' : IsChargeSequence h') (ht : chargeTimeTest h = chargeTimeTest h')
    (w : List (Field × 𝓢(Space,ℂ))) (hc : ∀ p ∈ w, HasCompactSupport p.2) :
    ∃ N : ℕ, ∀ R ≥ N, ∀ S ≥ N, ∀ z y μ α (ψ : T.domain),
      T.supercurrent z y μ α (h R) (T.word w ψ) -
        chargeWordSign w • T.word w (T.supercurrent z y μ α (h R) ψ) =
      T.supercurrent z y μ α (h' S) (T.word w ψ) -
        chargeWordSign w • T.word w (T.supercurrent z y μ α (h' S) ψ) := by
  obtain ⟨N,H⟩ := hw.charge_word_shell hh hh' ht w hc
  refine ⟨N,fun R hR S hS z y μ α ψ => ?_⟩
  have he := H R hR S hS z y μ α ψ
  rw [hw.supercurrent_sub,hw.supercurrent_sub,charge_word_sub,smul_sub] at he
  exact sub_eq_sub_iff_sub_eq_sub.mp he

end IsWightman

end
end Paper
