import Recovered.Winding
import BasedLoop

/-! The estimate uses the actual based SU(2) readings on one history. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
variable {M : Type*}

def sample (A : Config n) (z : M → LoopSlot n) (m : M) := (z m).read A

theorem sample_unit (A : Config n) (z : M → LoopSlot n) (l : List M) :
    ‖(l.map (sample A z)).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons,List.prod_cons,norm_mul]
    exact mul_le_one₀ (loop_absolute A (z m)) (norm_nonneg _) ih

theorem local_item (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (z : M → LoopSlot n) (l : List M) {m : M} (hm : m ∈ l) (h : (z m).long = false) :
    ‖(l.map (sample A z)).prod‖ ≤ chartPrice s * (n:ℝ)⁻¹^2 := by
  induction l with
  | nil => simp at hm
  | cons t l ih =>
    rw [List.map_cons,List.prod_cons,norm_mul]
    rcases List.mem_cons.mp hm with rfl | h'
    · exact (mul_le_of_le_one_right (norm_nonneg _) (sample_unit A z l)).trans (loop_small q _ h)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (loop_absolute A (z t))).trans (ih h')

omit [NeZero n] in
theorem length_cost (z : M → LoopSlot n) (ρ : M → ℝ)
    (hw : ∀ m, (z m).long = true → (n:ℝ) ≤ ρ m)
    (l : List M) (h : ∀ m ∈ l, (z m).long = true) :
    (l.length:ℝ)*n ≤ (l.map ρ).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have u := hw m (h m (by simp))
    have v := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one,List.map_cons,List.sum_cons]
    linarith only [u,v]

def markPrice (s : Selection) := max (chartPrice s) 1

theorem mark_pos (s : Selection) : 0 < markPrice s :=
  zero_lt_one.trans_le (le_max_right _ _)

theorem word_cost (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (z : M → LoopSlot n) (l : List M)
    (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hw : (∀ m ∈ l, (z m).long = true) → (k:ℝ)*n ≤ r)
    (h : window n k a) :
    ‖(l.map (sample A z)).prod‖ ≤ rootedWeight a r * (markPrice s * (n:ℝ)⁻¹^2) := by
  have hp := mark_pos s
  by_cases e : ∃ m ∈ l, (z m).long = false
  · obtain ⟨m,hm,he⟩ := e
    exact (local_item q z l hm he).trans
      ((mul_le_mul_of_nonneg_right (le_max_left (chartPrice s) 1) (sq_nonneg _)).trans
       (le_mul_of_one_le_left (by positivity) (unit_pays ha hr)))
  · have v : ∀ m ∈ l, (z m).long = true := by
      intro m hm
      exact Bool.eq_true_of_not_eq_false (fun t => e ⟨m,hm,t⟩)
    have d := (sample_unit A z l).trans (window_pays h ha (hw v))
    apply d.trans
    apply mul_le_mul_of_nonneg_left _ (rootedWeight_nonneg _ _ hr)
    exact le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)

#print axioms XuGap.MagneticGrid.Recovered.sample
#print axioms XuGap.MagneticGrid.Recovered.sample_unit
#print axioms XuGap.MagneticGrid.Recovered.local_item
#print axioms XuGap.MagneticGrid.Recovered.length_cost
#print axioms XuGap.MagneticGrid.Recovered.markPrice
#print axioms XuGap.MagneticGrid.Recovered.mark_pos
#print axioms XuGap.MagneticGrid.Recovered.word_cost

end XuGap.MagneticGrid.Recovered
end
