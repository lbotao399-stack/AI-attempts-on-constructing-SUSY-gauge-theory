import XuGap.Sprint171Margin

/-! Logical test of the hypotheses. A shared random sign is multiplied by
a spatial indicator. This table is inhomogeneous and is not a gauge model. -/
noncomputable section
open Finset Filter Topology MeasureTheory XuGap.Sprint110
namespace XuGap.Sprint171.Test
variable {n : ℕ}

def mask (x : Point n) (i : ℕ) (b : Fin n) : ℂ :=
  if ∀ a, -(i : ℤ) ≤ x b a ∧ x b a ≤ i then 1 else 0

def factors (x : Point n) (i : ℕ) (T : Finset (Fin n)) := ∏ b ∈ T, mask x i b

theorem factors_inside {x : Point n} {i : ℕ} (hx : x ∈ box n i) (T : Finset (Fin n)) :
    factors x i T = 1 := by
  exact prod_eq_one fun b _ => if_pos (in_box.mp hx b)

theorem factors_outside {x : Point n} {i : ℕ} (hx : x ∉ box n i) :
    factors x i univ = 0 := by
  rw [in_box] at hx
  obtain ⟨b, hb⟩ := not_forall.mp hx
  exact prod_eq_zero (mem_univ b) (if_neg hb)

def truncated (n : ℕ) (ξ : ℂ) : Record n := fun x l =>
  { r := fun T => factors x l.1 T * moment ξ T.card
    dr := fun T => factors x l.1 T * moment ξ (T.card+1)
    e := fun T => if T = ∅ then 1 else 0
    w := fun _ => 0
    hr := by simp [factors, moment]
    he := by simp }

theorem conv_unit (f : Table (Fin n)) : conv f (fun T => if T = ∅ then 1 else 0) = f := by
  funext S
  unfold conv
  rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl S))]
  · simp
  · intro T ht hne
    have h : S \ T ≠ ∅ := fun hz => hne (Subset.antisymm (mem_powerset.mp ht)
      (sdiff_eq_empty_iff_subset.mp hz))
    simp [h]

theorem full_tables (ξ : ℂ) (x : Point n) (l : Stage) :
    (truncated n ξ x l).full = (truncated n ξ x l).r ∧
    (truncated n ξ x l).root = (truncated n ξ x l).dr := by
  refine ⟨conv_unit _, ?_⟩
  unfold Split.root
  simp only [truncated, conv_unit]
  funext S
  simp [conv]

theorem eventually_inside (x : Point n) : ∀ᶠ i in atTop, x ∈ box n i := by
  simp only [in_box]
  apply Filter.eventually_all.mpr
  intro b
  apply Filter.eventually_all.mpr
  intro a
  filter_upwards [eventually_ge_atTop (x b a).natAbs] with i hi
  omega

theorem selected {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsProbabilityMeasure μ]
    {v : Λ → ℂ} {ξ : ℂ} (hsq : ∀ᵐ t ∂μ, v t ^ 2 = ξ) (hz : ∫ t, v t ∂μ = 0) (n : ℕ) :
    Selected (truncated n ξ) μ v := by
  constructor
  · intro x
    exact Eventually.of_forall fun l => by rw [(full_tables ξ x l).2]; simp [truncated, moment]
  · intro x T
    refine ⟨fun i => factors x i T * moment ξ T.card, Eventually.of_forall fun i => ?_, ?_⟩
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun j => (congrFun (full_tables ξ x (i,j)).1 T).symm
    · rw [unscaled_moment hsq hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_inside x] with i hi
      rw [factors_inside hi, one_mul]
  · intro x T
    refine ⟨fun i => factors x i T * moment ξ (T.card+1), Eventually.of_forall fun i => ?_, ?_⟩
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun j => (congrFun (full_tables ξ x (i,j)).2 T).symm
    · rw [unscaled_moment hsq hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_inside x] with i hi
      rw [factors_inside hi, one_mul]

def no_charges (n : ℕ) (ξ : ℂ) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    Charges (truncated n ξ) H where
  A := 0
  D := 0
  L := 1
  q := 1/2
  hA := le_rfl
  hD := le_rfl
  hq := by norm_num
  hq' := by norm_num
  grows := hH
  shells := by
    refine Eventually.of_forall fun l => ⟨{
      depth := 0
      r := fun s => 2^s
      fee := fun _ _ _ => 0
      pos := fun _ => by positivity
      scales := ?_
      nonneg := fun _ _ _ => le_rfl
      spatial := ?_
      cover := by simp
      decompose := by simp [truncated] }⟩
    · intro s
      rw [← pow_mul, mul_comm, pow_mul, ← inv_pow, one_div]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    · intro s k
      refine ⟨fun _ _ => ⟨0, by omega⟩, ?_⟩
      intro x
      have he := x.2
      simp at he

theorem truncated_jet (ξ : ℂ) (hn : n ≤ 5) (x : Point n) (l : Stage) :
    terminalAt (truncated n ξ) l x = factors x l.1 univ * connected ξ n := by
  let a := fun T : Finset (Fin n) => moment ξ T.card
  let b := fun T : Finset (Fin n) => moment ξ (T.card+1)
  let Z := fun T => factors x l.1 T * jet a b T
  let p := truncated n ξ x l
  have hj : jet p.r p.dr = Z := by
    apply jet_unique _ _ _ p.hr
    funext S
    have h1 : a ∅ = 1 := by simp [a, moment]
    change ∑ T ∈ S.powerset, Z T * (factors x l.1 (S \ T) * a (S \ T)) =
      factors x l.1 S * b S
    rw [← jet_identity a b h1 S, mul_sum]
    apply sum_congr rfl
    intro T ht
    have hf : factors x l.1 (S \ T) * factors x l.1 T = factors x l.1 S :=
      prod_sdiff (mem_powerset.mp ht)
    unfold Z
    rw [← hf]
    ring
  change jet p.r p.dr univ = _
  rw [hj]
  simp only [Z, a, b, mixed_jet ξ n hn, card_univ, Fintype.card_fin]

end XuGap.Sprint171.Test

#print axioms XuGap.Sprint171.Test.factors_inside
#print axioms XuGap.Sprint171.Test.factors_outside
#print axioms XuGap.Sprint171.Test.conv_unit
#print axioms XuGap.Sprint171.Test.full_tables
#print axioms XuGap.Sprint171.Test.eventually_inside
#print axioms XuGap.Sprint171.Test.selected
#print axioms XuGap.Sprint171.Test.no_charges
#print axioms XuGap.Sprint171.Test.truncated_jet
