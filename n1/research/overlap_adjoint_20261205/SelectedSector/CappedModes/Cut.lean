import BalancedMass.Path

/-! The smallest common bound for all counts through k at a fixed scale. Only the first k modes can contribute an increase. -/
namespace XuGap.CappedModes
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (weight leading product)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ℝ) (hr : 0 < r) (k : ℕ)
local notation "v" => fun i => weight (ModeProduct.spectrum A i)

def envelope : ℕ → ℝ
  | 0 => leading A 0
  | j+1 => max (envelope j) (leading A (j+1) * r^(j+1))

theorem le_iff (C : ℝ) :
    envelope A r k ≤ C ↔ ∀ j ≤ k, leading A j * r^j ≤ C := by
  induction k with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope,max_le_iff,ih]
    constructor
    · rintro ⟨h,t⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with e|e
      · exact e.symm ▸ t
      exact h j (Nat.le_of_lt_succ e)
    · intro h
      exact ⟨fun j hj => h j (by omega),h _ le_rfl⟩

theorem slot (j : ℕ) (h : j ≤ k) :
    leading A j * r^j ≤ envelope A r k :=
  (le_iff A r k _).mp le_rfl j h

theorem vacuum : leading A 0 ≤ envelope A r k := by
  simpa using slot A r k 0 (Nat.zero_le _)

theorem nonnegative : 0 ≤ envelope A r k :=
  (ModeProduct.leading_nonneg A 0).trans (vacuum A r k)

theorem monotone : Monotone (envelope A r) := by
  intro l j h
  exact (le_iff A r l _).mpr fun i v0 => slot A r j i (v0.trans h)

include hr in
theorem capped : envelope A r k ≤ product A r := by
  rw [le_iff]
  exact fun j _ => (ModeProduct.characterization A j _).mp le_rfl r hr

include hr in
theorem bound [Nonempty ι] (a : ‖A‖ ≤ 1) (u : r ≤ 1) : envelope A r k ≤ 1 :=
  (capped A r hr k).trans (ModeProduct.upper _ _ a u)

theorem measurable [Nonempty ι] [MeasurableSpace (Matrix ι ι ℂ)]
    [BorelSpace (Matrix ι ι ℂ)] :
    Measurable (fun M : Matrix ι ι ℂ => envelope M r k) := by
  have h (j : ℕ) : Measurable (fun M : Matrix ι ι ℂ => leading M j) :=
    measurable_of_Iio (fun b => (ModeProduct.sublevel (ι:=ι) j b).measurableSet)
  induction k with
  | zero => exact h 0
  | succ j ih =>
    simp only [envelope]
    exact ih.max ((h _).mul_const _)

end

/-! At a dividing threshold the capped determinant attains the optimal product. The maximum over the row counts has no extra combinatorial factor. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (weight leading product)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ℝ) (hr : 0 < r) (k : ℕ)
local notation "v" => fun i => weight (ModeProduct.spectrum A i)
variable (s : Finset ι) (t : ℝ) (z : 0 ≤ t)
    (low : ∀ i ∈ s, weight (ModeProduct.spectrum A i) ≤ t) (high : ∀ i ∈ sᶜ, t ≤ weight (ModeProduct.spectrum A i))

include z low high in
theorem dividing : product A t = leading A s.card * t^s.card := by
  rw [ModeProduct.saturate A s t low,ModeProduct.exact_product A s t z low high]
  congr 1
  exact Finset.prod_congr rfl fun i h => max_eq_right (high i h)

include hr z low high in
theorem below (u : t ≤ r) :
    envelope A r s.card = leading A s.card * r^s.card := by
  refine le_antisymm ((le_iff A r _ _).mpr ?_) (slot _ _ _ _ le_rfl)
  intro j hj
  rcases hj.eq_or_lt with e|e
  · rw [e]
  rcases z.eq_or_lt with h|h
  · have y : s ⊆ Finset.univ.filter (fun i => ModeProduct.spectrum A i = 0) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ModeProduct.weight_zero A i).mp
        (le_antisymm ((low i hi).trans_eq h.symm) (Real.sqrt_nonneg _))⟩
    rw [ModeProduct.vanish A j (e.trans_le (Finset.card_le_card y)),zero_mul]
    exact mul_nonneg (ModeProduct.leading_nonneg _ _) (by positivity)
  have w := ModeProduct.optimal A j t h
  rw [dividing A s t z low high,show s.card = s.card-j+j from (Nat.sub_add_cancel hj).symm,
    pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_pos h _).ne',Nat.sub_add_cancel hj] at w
  refine (mul_le_mul_of_nonneg_right (w.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ z u _) (ModeProduct.leading_nonneg _ _))) (pow_nonneg hr.le j)).trans ?_
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel hj]

end

/-! Clip exactly the modes below the scale within the k smallest modes. All other factors, including ties, stay unchanged. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (weight leading product)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ℝ) (hr : 0 < r) (k : ℕ)
local notation "v" => fun i => weight (ModeProduct.spectrum A i)
variable (s : Finset ι) (t : ℝ) (z : 0 ≤ t)
    (low : ∀ i ∈ s, weight (ModeProduct.spectrum A i) ≤ t) (high : ∀ i ∈ sᶜ, t ≤ weight (ModeProduct.spectrum A i))

local notation "near" => Finset.univ.filter (fun i => v i < r)

include hr in
theorem covered (h : (near).card ≤ k) : envelope A r k = product A r := by
  refine le_antisymm (capped A r hr k) ?_
  have a (i : ι) (f : i ∈ near) : v i ≤ r := (Finset.mem_filter.mp f).2.le
  have b (i : ι) (f : i ∈ nearᶜ) : r ≤ v i :=
    le_of_not_gt (fun g => Finset.mem_compl.mp f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩))
  rw [dividing A near r hr.le a b]
  exact slot A r k (near).card h

include hr z low high in
theorem exact_cut :
    envelope A r s.card =
      (∏ i ∈ sᶜ, v i) * (∏ i ∈ s, max r (v i)) := by
  rcases le_total t r with u|u
  · rw [below A r hr s t z low high u,ModeProduct.exact_product A s t z low high,
      ← Finset.prod_const]
    congr 1
    exact Finset.prod_congr rfl fun i h => (max_eq_left ((low i h).trans u)).symm
  have b : near ⊆ s := by
    intro i h
    by_contra g
    exact not_lt.mpr (u.trans (high i (Finset.mem_compl.mpr g))) (Finset.mem_filter.mp h).2
  rw [covered A r hr _ (Finset.card_le_card b),ModeProduct.product,
    ← Finset.prod_compl_mul_prod s]
  exact congrArg (fun x => x * ∏ i ∈ s, max r (v i))
    (Finset.prod_congr rfl fun i h => max_eq_right (u.trans (high i h)))

include hr in
theorem only_smallest (h : k ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = k ∧ (∀ i ∈ s, ∀ l ∈ sᶜ, v i ≤ v l) ∧
      envelope A r k = (∏ i ∈ sᶜ, v i) * ∏ i ∈ s, max r (v i) := by
  obtain ⟨w,u,a,b,c,d⟩ := ModeProduct.select A k h
  exact ⟨w,a,fun i e l f => (c i e).trans (d l f),by rw [← a,exact_cut A r hr w u b c d]⟩

include hr in
theorem positive_iff (h : k ≤ Fintype.card ι) :
    0 < envelope A r k ↔
      (Finset.univ.filter (fun i => ModeProduct.spectrum A i = 0)).card ≤ k := by
  rw [← ModeProduct.positive_iff A k h]
  constructor
  · intro w
    obtain ⟨f,u,a,b,c,d⟩ := ModeProduct.select A k h
    rw [← a,exact_cut A r hr f u b c d] at w
    rw [← a,ModeProduct.exact_product A f u b c d]
    exact pos_of_mul_pos_left w (Finset.prod_nonneg (fun i _ => le_max_of_le_left hr.le))
  · intro w
    exact (mul_pos w (pow_pos hr k)).trans_le (slot _ _ _ _ le_rfl)

end

end
end XuGap.CappedModes
#print axioms XuGap.CappedModes.envelope
#print axioms XuGap.CappedModes.le_iff
#print axioms XuGap.CappedModes.slot
#print axioms XuGap.CappedModes.vacuum
#print axioms XuGap.CappedModes.nonnegative
#print axioms XuGap.CappedModes.monotone
#print axioms XuGap.CappedModes.capped
#print axioms XuGap.CappedModes.bound
#print axioms XuGap.CappedModes.measurable
#print axioms XuGap.CappedModes.dividing
#print axioms XuGap.CappedModes.below
#print axioms XuGap.CappedModes.covered
#print axioms XuGap.CappedModes.exact_cut
#print axioms XuGap.CappedModes.only_smallest
#print axioms XuGap.CappedModes.positive_iff
