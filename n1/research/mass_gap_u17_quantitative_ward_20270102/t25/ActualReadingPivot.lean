import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The literal accumulated-reading/pivot receiver for ScheduleBreaking(7),(11)
and the altered-law Step25 compact reading continuation. The physical source
must supply the actual marked row and each transport estimate. -/
namespace Paper.Step25ActualReadingPivot
noncomputable section
open scoped BigOperators

/-- Reverse chronological adjacent-step relative losses: first entry is
`4 C_{J_N}/L_N`. -/
def tailLeak : List ℝ → ℝ
  | [] => 0
  | a::as => a * (1 + tailLeak as)

theorem tailLeak_range (xs : List ℝ)
    (hx : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1/3) : 0 ≤ tailLeak xs ∧ tailLeak xs ≤ 1/2 := by
  induction xs with
  | nil => simp [tailLeak]
  | cons a as ih =>
    have ha := hx a (by simp)
    have hs := ih (fun b hb => hx b (by simp [hb]))
    rw [tailLeak]
    constructor
    · exact mul_nonneg ha.1 (by linarith)
    · calc
        a * (1 + tailLeak as) ≤ (1/3 : ℝ) * (1 + tailLeak as) :=
          mul_le_mul_of_nonneg_right ha.2 (by linarith)
        _ ≤ 1/2 := by linarith

/-- All earlier leakage is paid by the finest step, with one factor 3/2. -/
theorem tailLeak_finest (a : ℝ) (as : List ℝ) (ha : 0 ≤ a)
    (hs : ∀ b ∈ as, 0 ≤ b ∧ b ≤ 1/3) :
    tailLeak (a::as) ≤ 3/2 * a := by
  rw [tailLeak]
  have h := (tailLeak_range as hs).2
  calc
    a * (1 + tailLeak as) ≤ a * (3/2 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) ha
    _ = 3/2 * a := by ring

/-- The exact accumulating list of suffix-product budgets, in order from
finest to coarsest. Its sum is precisely the previous recursion. -/
def budgets : List ℝ → List ℝ
  | [] => []
  | a::as => a :: (budgets as).map (fun b => a*b)

private theorem sum_map_mul (a : ℝ) (xs : List ℝ) :
    (xs.map (fun b => a*b)).sum = a * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem budgets_sum (xs : List ℝ) : (budgets xs).sum = tailLeak xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [budgets,List.sum_cons,sum_map_mul,ih,tailLeak]
    ring

/-- The accumulated actual reading error has the physical budget of (10)
after multiplication by its own inverse reading matrices, not independent
fits per external profile. -/
theorem sum_norm_le_budget {V : Type*} [NormedAddCommGroup V]
    (C : ℝ) (es : List V) (bs : List ℝ)
    (h : List.Forall₂ (fun e b => ‖e‖ ≤ C*b) es bs) :
    ‖es.sum‖ ≤ C*bs.sum := by
  induction h with
  | nil => simp
  | cons h hs ih =>
    simp only [List.sum_cons,mul_add]
    exact (norm_add_le _ _).trans (add_le_add h ih)

theorem actual_reading_leakage {V : Type*} [NormedAddCommGroup V]
    (C a : ℝ) (as : List ℝ) (es : List V)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : ∀ b ∈ as, 0 ≤ b ∧ b ≤ 1/3)
    (he : List.Forall₂ (fun e b => ‖e‖ ≤ C*b) es (budgets (a::as))) :
    ‖es.sum‖ ≤ (3/2)*C*a := by
  have hb := sum_norm_le_budget C es (budgets (a::as)) he
  rw [budgets_sum] at hb
  calc
    ‖es.sum‖ ≤ C*tailLeak (a::as) := hb
    _ ≤ C*(3/2*a) := mul_le_mul_of_nonneg_left (tailLeak_finest a as ha hs) hC
    _ = (3/2)*C*a := by ring

/-- Actual five-component charge-minus reading coordinates, `(v1,v2,x1,x2,x3)`,
with the classical readings of E1 and E2 after the fixed paper generator
conversion. The only fitted quotient cancels the fifth coordinate, not
one coefficient per measured probe. -/
def cOne : Fin 5 → ℂ := ![0,0,1,0,1]
def cTwo : Fin 5 → ℂ := ![0,0,0,0,1]

theorem physical_pivot (w1 w2 : Fin 5 → ℂ) (ε : ℝ)
    (he : 0 ≤ ε) (hsmall : ε ≤ 1/4)
    (h1 : ∀ i, ‖w1 i-cOne i‖ ≤ ε)
    (h2 : ∀ i, ‖w2 i-cTwo i‖ ≤ ε) :
    let q : ℂ := w1 4 / w2 4
    w2 4 ≠ 0 ∧ w1 4-q*w2 4 = 0 ∧ ‖q-1‖ ≤ 3*ε ∧ ‖q‖ ≤ 2 ∧
    (∀ i : Fin 5, i ≠ 4 → ‖w1 i-q*w2 i-cOne i‖ ≤ 3*ε) := by
  dsimp only
  have hb : 1-ε ≤ ‖w2 4‖ := by
    have h := h2 4
    change ‖w2 4-(1:ℂ)‖ ≤ ε at h
    have t : ‖(1:ℂ)‖ ≤ ‖w2 4‖+‖1-w2 4‖ := by
      have t := norm_add_le (w2 4) (1-w2 4)
      rw [show w2 4 + (1-w2 4)=1 by ring] at t
      exact t
    rw [norm_one,norm_sub_rev] at t
    linarith
  have hb' : 0 < ‖w2 4‖ := by linarith
  have hn := norm_pos_iff.mp hb'
  have ha : ‖w1 4-(1:ℂ)‖ ≤ ε := h1 4
  have hc : ‖w2 4-(1:ℂ)‖ ≤ ε := h2 4
  have hd : ‖w1 4-w2 4‖ ≤ 2*ε := by
    rw [show w1 4-w2 4=(w1 4-1)-(w2 4-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hq : ‖w1 4/w2 4-1‖ ≤ 3*ε := by
    rw [show w1 4/w2 4-1=(w1 4-w2 4)/w2 4 by field_simp,norm_div,div_le_iff₀ hb']
    calc
      ‖w1 4-w2 4‖ ≤ 2*ε := hd
      _ ≤ 3*ε*(1-ε) := by nlinarith [mul_nonneg he (show 1/4-ε≥0 by linarith)]
      _ ≤ 3*ε*‖w2 4‖ := mul_le_mul_of_nonneg_left hb (by linarith)
  have hq2 : ‖w1 4/w2 4‖ ≤ 2 := by
    rw [show w1 4/w2 4=(w1 4/w2 4-1)+1 by ring]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  refine ⟨hn, ?_,hq,hq2,?_⟩
  · field_simp
    ring
  intro i hi
  have ht : cTwo i = 0 := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (hi rfl).elim
  have hi2 := h2 i
  rw [ht,sub_zero] at hi2
  rw [show w1 i-w1 4/w2 4*w2 i-cOne i=(w1 i-cOne i)-w1 4/w2 4*w2 i by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hm := mul_le_mul hq2 hi2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith [h1 i]

/-- The current coordinates `(x1,x2)-v` in ScheduleBreaking(8), after
removing k1, remain genuinely nonzero and tend to the classical pair as
the actual normalized error tends to zero. -/
theorem current_pair_bound (w1 w2 : Fin 5 → ℂ) (ε : ℝ)
    (he : 0 ≤ ε) (hsmall : ε < 1/6)
    (h1 : ∀ i, ‖w1 i-cOne i‖ ≤ ε)
    (h2 : ∀ i, ‖w2 i-cTwo i‖ ≤ ε) :
    let q : ℂ := w1 4 / w2 4
    let v : Fin 5 → ℂ := fun i => w1 i-q*w2 i
    ‖(v 2-v 0)-1‖ ≤ 6*ε ∧ ‖v 3-v 1‖ ≤ 6*ε ∧ v 2-v 0 ≠ 0 := by
  dsimp only
  obtain ⟨_,_,_,_,h⟩ := physical_pivot w1 w2 ε he (by linarith) h1 h2
  have h0 := h 0 (by decide)
  have h1' := h 1 (by decide)
  have h2' := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp [cOne] at h0 h1' h2' h3
  have a : ‖(w1 2-w1 4/w2 4*w2 2-(w1 0-w1 4/w2 4*w2 0))-1‖ ≤ 6*ε := by
    rw [show w1 2-w1 4/w2 4*w2 2-(w1 0-w1 4/w2 4*w2 0)-1 =
      (w1 2-w1 4/w2 4*w2 2-1)-(w1 0-w1 4/w2 4*w2 0) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have b : ‖w1 3-w1 4/w2 4*w2 3-(w1 1-w1 4/w2 4*w2 1)‖ ≤ 6*ε :=
    (norm_sub_le _ _).trans (by linarith)
  refine ⟨a,b,?_⟩
  intro z
  rw [z,zero_sub,norm_neg,norm_one] at a
  linarith

end
end Paper.Step25ActualReadingPivot
#print axioms Paper.Step25ActualReadingPivot.tailLeak_finest
#print axioms Paper.Step25ActualReadingPivot.actual_reading_leakage
#print axioms Paper.Step25ActualReadingPivot.physical_pivot

#print axioms Paper.Step25ActualReadingPivot.current_pair_bound
