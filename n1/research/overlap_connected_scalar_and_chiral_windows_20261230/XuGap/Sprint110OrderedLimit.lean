import XuGap.Sprint110SamePeriod
import Mathlib.Order.Filter.Curry

/-! Fixed lists on one selected sequence. The outer index is the period.
No uniform cutoff onset across different periods is used. -/
noncomputable section
open Finset Filter Topology

namespace XuGap.Sprint110

def ordered : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem iterated_moment {u : ℕ × ℕ → ℂ} {v : ℕ → ℂ} {z : ℂ}
    (hi : ∀ᶠ i in atTop, Tendsto (fun j => u (i,j)) atTop (𝓝 (v i)))
    (ho : Tendsto v atTop (𝓝 z)) : Tendsto u ordered (𝓝 z) := by
  intro B hB
  obtain ⟨U, hUB, hU, hz⟩ := mem_nhds_iff.mp hB
  apply mem_curry_iff.mpr
  filter_upwards [hi, ho (hU.mem_nhds hz)] with i hcut hv
  exact hcut (mem_of_superset (hU.mem_nhds hv) hUB)

variable {ι : Type*} [DecidableEq ι]

theorem jet_limit (f g : ℕ × ℕ → Finset ι → ℂ) (u v : Finset ι → ℂ) (S : Finset ι)
    (hf : ∀ T ⊆ S, Tendsto (fun l => f l T) ordered (𝓝 (u T)))
    (hg : ∀ T ⊆ S, Tendsto (fun l => g l T) ordered (𝓝 (v T))) :
    Tendsto (fun l => jet (f l) (g l) S) ordered (𝓝 (jet u v S)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    simp only [jet_step _ _ S]
    apply (hg _ (Subset.refl S)).sub
    apply tendsto_finset_sum
    intro T ht
    have h := mem_ssubsets.mp ht
    exact (ih T h (fun V hv => hf _ (hv.trans h.1))
      (fun V hv => hg _ (hv.trans h.1))).mul (hf _ sdiff_subset)

theorem sign_limit (f g p q : ℕ × ℕ → Finset ι → ℂ) (S : Finset ι) (hne : S.Nonempty)
    (hf : ∀ T ⊆ S, Tendsto (fun l => f l T) ordered (𝓝 (evenM T.card)))
    (hg : ∀ T ⊆ S, Tendsto (fun l => g l T) ordered (𝓝 (evenM (T.card+1))))
    (hp : ∀ T ⊆ S, Tendsto (fun l => p l T) ordered (𝓝 (evenM (T.card+1))))
    (hq : ∀ T ⊆ S, Tendsto (fun l => q l T) ordered (𝓝 (evenM (T.card+2)))) :
    Tendsto (fun l => jet (pin (f l) (p l)) (pin (g l) (q l)) S) ordered (𝓝 0) := by
  rw [← show jet (fun _ => 1) (fun _ => 1) S = 0 from by
    rw [jet_constant, if_neg hne.ne_empty]]
  apply jet_limit
  · intro T ht
    simpa only [evenM_succ] using (hf T ht).add (hp T ht)
  · intro T ht
    simpa only [evenM_succ] using (hg T ht).add (hq T ht)

theorem odd_charge (f g : Finset ι → ℂ) (S : Finset ι) (hs : S.card % 2 = 0)
    (hf : ∀ T ⊆ S, T.card % 2 ≠ 0 → f T = 0)
    (hg : ∀ T ⊆ S, T.card % 2 = 0 → g T = 0) : jet f g S = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [jet_step, hg S (Subset.refl S) hs, sum_eq_zero, sub_zero]
    intro T ht
    have h := (mem_ssubsets.mp ht).1
    by_cases he : T.card % 2 = 0
    · rw [ih T (mem_ssubsets.mp ht) he (fun U hu => hf _ (hu.trans h))
        (fun U hu => hg _ (hu.trans h)), zero_mul]
    · have hc := card_le_card h
      rw [hf _ sdiff_subset (by rw [card_sdiff h]; omega), mul_zero]

/-- Even after removing every extracted scalar with bounded total absolute
cost, the signed sum on any fixed nonempty test window eventually exceeds
its cardinality minus that cost. -/
theorem terminal_window {α : Type*} (X : Finset α) (hx : X.Nonempty)
    (f g : α → ℕ × ℕ → Finset ι → ℂ) (S : Finset ι) (hS : S.card = 3 ∨ S.card = 5)
    (hf : ∀ x ∈ X, ∀ T ⊆ S, Tendsto (fun l => f x l T) ordered (𝓝 (evenM T.card)))
    (hg : ∀ x ∈ X, ∀ T ⊆ S, Tendsto (fun l => g x l T) ordered (𝓝 (evenM (T.card+1))))
    (scalar : ℕ × ℕ → α → ℂ) (C : ℝ)
    (hc : ∀ᶠ l in ordered, ∑ x ∈ X, ‖scalar l x‖ ≤ C) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      (X.card : ℝ) - C < ‖∑ x ∈ X, (jet (f x (i,j)) (g x (i,j)) S - scalar (i,j) x)‖ := by
  have hlim : Tendsto (fun l => ∑ x ∈ X, jet (f x l) (g x l) S) ordered
      (𝓝 (∑ _x ∈ X, plateau S.card)) := by
    apply tendsto_finset_sum
    intro x hx'
    rw [← jet_even S (by omega)]
    exact jet_limit _ _ _ _ S (hf x hx') (hg x hx')
  have hlt : (X.card : ℝ) < ‖∑ _x ∈ X, plateau S.card‖ := by
    rw [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    have hpos : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr hx
    rcases hS with hS | hS <;> norm_num [hS, plateau] <;> linarith
  suffices ∀ᶠ l in ordered, (X.card : ℝ) - C <
      ‖∑ x ∈ X, (jet (f x l) (g x l) S - scalar l x)‖ from this
  filter_upwards [hlim.norm.eventually (lt_mem_nhds hlt), hc] with l h hsc
  rw [sum_sub_distrib]
  have ht := norm_add_le ((∑ x ∈ X, jet (f x l) (g x l) S) - ∑ x ∈ X, scalar l x)
    (∑ x ∈ X, scalar l x)
  rw [sub_add_cancel] at ht
  have hw := (norm_sum_le X (scalar l)).trans hsc
  change (X.card : ℝ) < ‖∑ x ∈ X, jet (f x l) (g x l) S‖ at h
  linarith

end XuGap.Sprint110

#print axioms XuGap.Sprint110.iterated_moment
#print axioms XuGap.Sprint110.jet_limit
#print axioms XuGap.Sprint110.sign_limit
#print axioms XuGap.Sprint110.odd_charge
#print axioms XuGap.Sprint110.terminal_window
