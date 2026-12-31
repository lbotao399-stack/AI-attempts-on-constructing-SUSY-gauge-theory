import ChargeLimit.TransportPaid

/-! A fixed increasing exponent and a fixed majorant before the ratios are chosen. Only the visited edges have to fit the budget. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

structure Budget where
  m : ℕ → ℕ
  B : ℕ → ℝ
  positive : ∀ j, m j ≠ 0
  grows : Tendsto m atTop atTop

def Budget.Covers (b : Budget) (p : Prices) (N : ℕ) :=
  ∀ j, j < N → p.cost j ≤ b.B j ∧ (4*p.cost j)^(b.m j) ≤ p.L j

lemma Budget.eventual (b : Budget) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, ∀ j ≥ k, (3:ℝ) / b.m j ≤ δ := by
  have he : Tendsto (fun j => (b.m j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp b.grows
  exact eventually_atTop.1 ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop he |>.eventually
    (ge_mem_nhds hδ))

def Budget.tax (b : Budget) (k j : ℕ) := if j < k then 4 * (max 1 (b.B j))^3 else 1

lemma Budget.one (b : Budget) (k j : ℕ) : 1 ≤ b.tax k j := by
  rw [tax]
  split
  · have hp := one_le_pow₀ (le_max_left (1:ℝ) (b.B j)) (n:=3)
    linarith
  exact le_rfl

open Finset

def Budget.reserve (b : Budget) (k : ℕ) := ∏ j ∈ Ico 0 k, b.tax k j

lemma Budget.reserve_pos (b : Budget) (k : ℕ) : 0 < b.reserve k :=
  zero_lt_one.trans_le (one_le_prod fun _ _ => b.one _ _)

lemma Budget.reserve_le (b : Budget) (k N : ℕ) :
    ∏ j ∈ Ico 0 N, b.tax k j ≤ b.reserve k := by
  have he : ∏ j ∈ Ico 0 N, b.tax k j = ∏ j ∈ Ico 0 (min N k), b.tax k j := by
    symm
    apply prod_subset
    · exact fun _ hj => mem_Ico.mpr ⟨Nat.zero_le _,lt_of_lt_of_le
        (mem_Ico.mp hj).2 (min_le_left _ _)⟩
    intro j hj hn
    have h : ¬j < k := fun hk => hn
      (mem_Ico.mpr ⟨Nat.zero_le _,lt_min (mem_Ico.mp hj).2 hk⟩)
    exact if_neg h
  rw [he]
  exact prod_le_prod_of_subset_of_one_le
    (fun _ hj => mem_Ico.mpr ⟨Nat.zero_le _,lt_of_lt_of_le
      (mem_Ico.mp hj).2 (min_le_right _ _)⟩)
    (fun _ _ => zero_le_one.trans (b.one _ _)) (fun _ _ _ => b.one _ _)

end ChargeLimit.Transport
