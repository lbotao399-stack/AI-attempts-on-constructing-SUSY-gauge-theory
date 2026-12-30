import XuGap.Sprint171Extraction

/-! The unscaled coefficient in the common mixed functional.
The entire limiting table uses one sector value, with no choice of square root. -/
noncomputable section
open Finset Filter Topology MeasureTheory XuGap.Sprint110
namespace XuGap.Sprint171

def moment (ξ : ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then ξ ^ (n / 2) else 0

/-- The argument counts followers, not total marks. -/
def connected (ξ : ℂ) (n : ℕ) : ℂ :=
  if n = 1 then ξ else if n = 3 then -2 * ξ^2 else if n = 5 then 16 * ξ^3 else 0

theorem triangle_coefficients (ξ : ℂ) (n : ℕ) (hn : n ≤ 5) :
    ∑ j ∈ range (n+1), n.choose j • (connected ξ j * moment ξ (n-j)) =
      moment ξ (n+1) := by
  interval_cases n <;>
    norm_num [sum_range_succ, Nat.choose, connected, moment, nsmul_eq_mul] <;> ring

theorem mixed_jet (ξ : ℂ) (n : ℕ) (hn : n ≤ 5) :
    jet (fun T : Finset (Fin n) => moment ξ T.card)
      (fun T => moment ξ (T.card+1)) = (fun T => connected ξ T.card) := by
  apply jet_unique _ _ _ (by simp [moment])
  funext S
  have hS : S.card ≤ 5 := (card_le_univ S).trans (by simpa using hn)
  unfold conv
  rw [sum_powerset, ← triangle_coefficients ξ S.card hS]
  apply sum_congr rfl
  intro j _
  rw [← card_powersetCard j S, ← sum_const]
  apply sum_congr rfl
  intro T hT
  obtain ⟨ht, hj⟩ := mem_powersetCard.mp hT
  simp only [card_sdiff ht, hj]

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
  {v : Λ → ℂ} {ξ : ℂ}

theorem unscaled_moment (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (hz : ∫ t, v t ∂μ = 0)
    (n : ℕ) : (∫ t, v t ^ n ∂μ) = moment ξ n := by
  have he : ∀ᵐ t ∂μ, v t ^ n = ξ ^ (n/2) * v t ^ (n%2) := by
    filter_upwards [hsq] with t ht
    rw [← ht, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [integral_congr_ae he, integral_const_mul]
  unfold moment
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [show n % 2 = 1 by omega, hz]

abbrev Stage := ℕ × ℕ
abbrev Point (n : ℕ) := Fin n → Fin 3 → ℤ
abbrev Record (n : ℕ) := Point n → Stage → Split (Fin n)

/-- First take the cutoff limit at a fixed retained period. -/
def TwoLimits (u : Stage → ℂ) (z : ℂ) : Prop :=
  ∃ w : ℕ → ℂ, (∀ᶠ i in atTop, Tendsto (fun j => u (i,j)) atTop (𝓝 (w i))) ∧
    Tendsto w atTop (𝓝 z)

theorem TwoLimits.tail {u : Stage → ℂ} {z : ℂ} (h : TwoLimits u z) :
    Tendsto u ordered (𝓝 z) := by
  obtain ⟨_, hi, ho⟩ := h
  exact iterated_moment hi ho

variable {n : ℕ} {P : Record n}

/-- Every finite sublist on the *same* registered tails, including the
one-point charge selection. No statement about the terminal limit. -/
structure Selected (P : Record n) (μ : Measure Λ) (v : Λ → ℂ) : Prop where
  blank : ∀ x, ∀ᶠ l in ordered, (P x l).root ∅ = 0
  withoutRoot : ∀ x T, TwoLimits (fun l => (P x l).full T) (∫ t, v t ^ T.card ∂μ)
  keep : ∀ x T, TwoLimits (fun l => (P x l).root T) (∫ t, v t ^ (T.card+1) ∂μ)

omit [IsProbabilityMeasure μ] in
theorem Selected.mean_zero (h : Selected P μ v) : ∫ t, v t ∂μ = 0 := by
  let x : Point n := fun _ _ => 0
  have hz : Tendsto (fun l => (P x l).root ∅) ordered (𝓝 0) :=
    tendsto_const_nhds.congr' ((h.blank x).mono fun _ h0 => h0.symm)
  letI : NeBot ordered := by
    refine ⟨fun he => ?_⟩
    have hb : ∀ᶠ _l in ordered, False := by rw [he]; simp
    change ∀ᶠ _i : ℕ in atTop, ∀ᶠ _j : ℕ in atTop, False at hb
    obtain ⟨_, hi⟩ := hb.exists
    exact hi.exists.choose_spec
  simpa using tendsto_nhds_unique (h.keep x ∅).tail hz

theorem Selected.full_limit (h : Selected P μ v) (hn : n ≤ 5)
    (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (x : Point n) :
    Tendsto (fun l => (P x l).terminal univ + (P x l).w univ)
      ordered (𝓝 (connected ξ n)) := by
  have hh : Tendsto (fun l => jet (P x l).full (P x l).root univ) ordered
      (𝓝 (jet (fun T : Finset (Fin n) => moment ξ T.card)
        (fun T => moment ξ (T.card + 1)) univ)) := by
    apply jet_limit
    · intro T _
      rw [← unscaled_moment hsq h.mean_zero]
      exact (h.withoutRoot x T).tail
    · intro T _
      rw [← unscaled_moment hsq h.mean_zero]
      exact (h.keep x T).tail
  simpa only [Split.extract, Pi.add_apply, mixed_jet ξ n hn, card_univ, Fintype.card_fin] using hh

end XuGap.Sprint171

#print axioms XuGap.Sprint171.triangle_coefficients
#print axioms XuGap.Sprint171.mixed_jet
#print axioms XuGap.Sprint171.unscaled_moment
#print axioms XuGap.Sprint171.TwoLimits.tail
#print axioms XuGap.Sprint171.Selected.mean_zero
#print axioms XuGap.Sprint171.Selected.full_limit
