import XuGap.Sprint110RootedJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite error bound before any exchange of limits. The sign experiment
adds one distinguished bilinear in the numerator of the same functional. -/
noncomputable section
open Finset

namespace XuGap.Sprint110
variable {ι : Type*} [DecidableEq ι]

/-- No consistency or translation of the mixed errors is required. -/
theorem jet_error (f g u v : Finset ι → ℂ) (S : Finset ι) (hs : S.card ≤ 5)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ T ⊆ S, ‖f T‖ ≤ 2)
    (hc : ∀ T ⊆ S, ‖jet u v T‖ ≤ 16)
    (ef : ∀ T ⊆ S, ‖f T - u T‖ ≤ δ)
    (eg : ∀ T ⊆ S, ‖g T - v T‖ ≤ δ) :
    ‖jet f g S - jet u v S‖ ≤ 1024 ^ S.card * δ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · subst S
      simpa [jet_step f g ∅, jet_step u v ∅, ssubsets] using eg ∅ (Subset.refl ∅)
    let B : ℝ := 1024 ^ (S.card - 1) * δ
    have hB : δ ≤ B := le_mul_of_one_le_left hδ (one_le_pow₀ (by norm_num))
    have hb := le_trans hδ hB
    have hterm : ∀ T ∈ S.ssubsets,
        ‖jet f g T * f (S \ T) - jet u v T * u (S \ T)‖ ≤ 18 * B := by
      intro T ht
      have hst := mem_ssubsets.mp ht
      have hsub : T ⊆ S := hst.1
      have hlt := card_lt_card hst
      have htB : ‖jet f g T - jet u v T‖ ≤ B := by
        apply (ih T hst (by omega) (fun X h => hf X (h.trans hsub))
          (fun X h => hc X (h.trans hsub)) (fun X h => ef X (h.trans hsub))
          (fun X h => eg X (h.trans hsub))).trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hδ
      rw [show jet f g T * f (S \ T) - jet u v T * u (S \ T) =
          (jet f g T - jet u v T) * f (S \ T) +
          jet u v T * (f (S \ T) - u (S \ T)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 := mul_le_mul htB (hf (S \ T) sdiff_subset) (norm_nonneg _) hb
      have h2 := mul_le_mul (hc T hsub) ((ef (S \ T) sdiff_subset).trans hB)
        (norm_nonneg _) (by norm_num)
      linarith
    have hn : (S.ssubsets.card : ℝ) ≤ 32 := by
      have h1 : S.ssubsets.card ≤ S.powerset.card := card_le_card (erase_subset _ _)
      rw [card_powerset] at h1
      have h2 : 2 ^ S.card ≤ (32 : ℕ) := by interval_cases S.card <;> norm_num
      exact_mod_cast h1.trans h2
    have hp := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hpow : (1024 : ℝ) ^ S.card * δ = 1024 * B := by
      unfold B
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
    rw [jet_step, jet_step u, sub_sub_sub_comm, ← sum_sub_distrib, hpow]
    apply (norm_sub_le _ _).trans
    refine (add_le_add (eg S (Subset.refl S)) ((norm_sum_le _ _).trans
      (sum_le_sum hterm))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hn hb]

/-- Both possible signs use the same convention after division by the signed root. -/
def pin (f withPin : Finset ι → ℂ) (T : Finset ι) : ℂ := f T + withPin T

omit [DecidableEq ι] in
theorem pin_unit (f withPin : Finset ι → ℂ) (hf : f ∅ = 1) (hp : withPin ∅ = 0) :
    pin f withPin ∅ = 1 := by simp [pin, hf, hp]

theorem pin_moment {a b : ℂ} {n : ℕ} {δ : ℝ}
    (ha : ‖a - evenM n‖ ≤ δ) (hb : ‖b - evenM (n+1)‖ ≤ δ) :
    ‖a+b-1‖ ≤ 2*δ := by
  rw [← evenM_succ n, add_sub_add_comm, two_mul]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem sign_jet (f g p q : Finset ι → ℂ) (S : Finset ι) (hs : S.card ≤ 5)
    (hne : S.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) (hd : 2*δ ≤ 1)
    (ef : ∀ T ⊆ S, ‖f T - evenM T.card‖ ≤ δ)
    (eg : ∀ T ⊆ S, ‖g T - evenM (T.card+1)‖ ≤ δ)
    (ep : ∀ T ⊆ S, ‖p T - evenM (T.card+1)‖ ≤ δ)
    (eq : ∀ T ⊆ S, ‖q T - evenM (T.card+2)‖ ≤ δ) :
    ‖jet (pin f p) (pin g q) S‖ ≤ 1024 ^ S.card * (2*δ) := by
  have hfp : ∀ T ⊆ S, ‖pin f p T - 1‖ ≤ 2*δ :=
    fun T ht => pin_moment (ef T ht) (ep T ht)
  have hgq : ∀ T ⊆ S, ‖pin g q T - 1‖ ≤ 2*δ :=
    fun T ht => pin_moment (eg T ht) (eq T ht)
  have hnorm : ∀ T ⊆ S, ‖pin f p T‖ ≤ 2 := by
    intro T ht
    have h := norm_add_le (pin f p T - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith [hfp T ht]
  have hconst : ∀ T ⊆ S, ‖jet (fun _ => 1) (fun _ => 1) T‖ ≤ 16 := by
    intro T _
    rw [jet_constant]
    split <;> norm_num
  have h := jet_error _ _ _ _ S hs (by positivity : 0 ≤ 2*δ) hnorm hconst hfp hgq
  simpa only [jet_constant, if_neg hne.ne_empty, sub_zero] using h

theorem global_jet (f g : Finset ι → ℂ) (S : Finset ι) (hs : S.card ≤ 5)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (ef : ∀ T ⊆ S, ‖f T - evenM T.card‖ ≤ δ)
    (eg : ∀ T ⊆ S, ‖g T - evenM (T.card+1)‖ ≤ δ) :
    ‖jet f g S - plateau S.card‖ ≤ 1024 ^ S.card * δ := by
  have hnorm : ∀ T ⊆ S, ‖f T‖ ≤ 2 := by
    intro T ht
    have hm : ‖evenM T.card‖ ≤ 1 := by unfold evenM; split <;> norm_num
    have h := norm_add_le (f T - evenM T.card) (evenM T.card)
    rw [sub_add_cancel] at h
    linarith [ef T ht]
  have hc : ∀ T ⊆ S, ‖jet (fun U => evenM U.card) (fun U => evenM (U.card+1)) T‖ ≤ 16 := by
    intro T ht
    rw [jet_even T ((card_le_card ht).trans hs)]
    unfold plateau
    split_ifs <;> norm_num
  rw [← jet_even S hs]
  exact jet_error _ _ _ _ S hs hδ hnorm hc ef eg

end XuGap.Sprint110

#print axioms XuGap.Sprint110.jet_error
#print axioms XuGap.Sprint110.pin_unit
#print axioms XuGap.Sprint110.pin_moment
#print axioms XuGap.Sprint110.sign_jet
#print axioms XuGap.Sprint110.global_jet
