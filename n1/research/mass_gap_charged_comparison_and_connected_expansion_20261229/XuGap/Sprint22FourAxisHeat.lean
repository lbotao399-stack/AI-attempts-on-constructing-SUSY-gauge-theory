import XuGap.Sprint22ReflectedAxis

/-! Occupancy on the literal four-dimensional tile grid. The heat
comparison supplies one Cauchy inequality per half-cut and a common
extensive upper bound, including the transformed arrays. -/
noncomputable section
namespace XuGap.Sprint22
open List Real

abbrev Slab (p : ℕ) := Fin p → Fin p → Fin p → Bool
abbrev Grid (p : ℕ) := Fin p → Slab p

namespace Grid
variable {p : ℕ}

def mass (a : Slab p) : ℕ := ∑ i, ∑ j, ∑ k, if a i j k then 1 else 0
def count (g : Grid p) : ℕ := ∑ i, mass (g i)
def first (g : Grid p) := ofFn g
def second (g : Grid p) := ofFn fun j i k l => g i j k l
def third (g : Grid p) := ofFn fun k i j l => g i j k l
def fourth (g : Grid p) := ofFn fun l i j k => g i j k l

theorem first_count (g : Grid p) : count g = ((first g).map mass).sum := by
  simp only [first, count, map_ofFn, sum_ofFn, Function.comp_def]

theorem second_count (g : Grid p) : count g = ((second g).map mass).sum := by
  simp only [second, count, map_ofFn, sum_ofFn, Function.comp_def, mass]
  exact Finset.sum_comm

theorem third_count (g : Grid p) : count g = ((third g).map mass).sum := by
  simp only [third, count, map_ofFn, sum_ofFn, Function.comp_def, mass]
  rw [Finset.sum_comm (f := fun k i => ∑ j, ∑ l, if g i j k l then 1 else (0 : ℕ))]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem fourth_count (g : Grid p) : count g = ((fourth g).map mass).sum := by
  simp only [fourth, count, map_ofFn, sum_ofFn, Function.comp_def, mass]
  rw [Finset.sum_comm (f := fun l i => ∑ j, ∑ k, if g i j k l then 1 else (0 : ℕ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun l j => ∑ k, if g i j k l then 1 else (0 : ℕ))]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem flat_word {β : Type*} {f : Fin p → β} {b : β}
    (h : ofFn f ~r replicate p b) (i : Fin p) : f i = b :=
  eq_of_mem_replicate (h.mem_iff.mp ((mem_ofFn' _ _).mpr ⟨i,rfl⟩))

theorem flat_count (g : Grid p) (b : Bool) (h : ∀ i j k l, g i j k l = b) :
    count g = 0 ∨ count g = p ^ 4 := by
  cases b
  · left
    simp [count, mass, h]
  · right
    simp [count, mass, h]
    ring

end Grid

/-- The four cuts are on the same set of decorated states. Each child is
specified by its mask and its actual reading. No relation between the
readings of two different states with equal masks is required. -/
structure HeatCuts {α : Type*} (m : ℕ) (g : α → Grid (2*m)) (read : α → ℝ) : Prop where
  one : Halves m (fun x => Grid.first (g x)) read
  two : Halves m (fun x => Grid.second (g x)) read
  three : Halves m (fun x => Grid.third (g x)) read
  four : Halves m (fun x => Grid.fourth (g x)) read

theorem heat_occupation {α : Type*} {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : 0 ≤ K)
    (g : α → Grid (2*m)) (read : α → ℝ)
    (hpos : ∀ x, 0 ≤ read x) (hempty : ∀ x, Grid.count (g x) = 0 → read x ≤ 1)
    (hbulk : ∀ x, read x ≤ exp (K * (((2*m)^4 : ℕ) : ℝ)))
    (cuts : HeatCuts m g read) :
    ∀ x, read x ≤ exp (K * Grid.count (g x)) := by
  letI : NeZero (2 * m) := ⟨by omega⟩
  let P₁ : Slab (2*m) → Prop := fun a => ∀ i j k, a i j k = a 0 j k
  let P₂ : Slab (2*m) → Prop := fun a => ∀ i j k, a i j k = a 0 0 k
  let P₃ : Slab (2*m) → Prop := fun a => ∀ i j k, a i j k = a 0 0 0
  have h4 := reflected_axis hm hK _ read (fun x => Grid.count (g x)) Grid.mass
    (fun x => by simp [Grid.fourth]) (fun x => Grid.fourth_count (g x)) hpos hbulk cuts.four P₃
  have h3 := reflected_axis hm hK _ read (fun x => Grid.count (g x)) Grid.mass
    (fun x => by simp [Grid.third]) (fun x => Grid.third_count (g x)) hpos hbulk cuts.three P₂
  have h2 := reflected_axis hm hK _ read (fun x => Grid.count (g x)) Grid.mass
    (fun x => by simp [Grid.second]) (fun x => Grid.second_count (g x)) hpos hbulk cuts.two P₁
  have h1 := reflected_axis hm hK _ read (fun x => Grid.count (g x)) Grid.mass
    (fun x => by simp [Grid.first]) (fun x => Grid.first_count (g x)) hpos hbulk cuts.one (fun _ => True)
  suffices base : ∀ x a, P₃ a → Grid.fourth (g x) ~r replicate (2*m) a →
      read x ≤ exp (K * Grid.count (g x)) by
    have step3 : ∀ x a, P₂ a → Grid.third (g x) ~r replicate (2*m) a →
        read x ≤ exp (K * Grid.count (g x)) := by
      intro x a ha hf
      apply h4 base x
      rw [Grid.fourth, forall_mem_ofFn_iff]
      intro l i j k
      have e : ∀ i j k l, g x i j k l = a i j l := fun i j k l =>
        congrFun (congrFun (congrFun (Grid.flat_word hf k) i) j) l
      exact (e i j k l).trans ((ha i j l).trans (e 0 0 0 l).symm)
    have step2 : ∀ x a, P₁ a → Grid.second (g x) ~r replicate (2*m) a →
        read x ≤ exp (K * Grid.count (g x)) := by
      intro x a ha hf
      apply h3 step3 x
      rw [Grid.third, forall_mem_ofFn_iff]
      intro k i j l
      have e : ∀ i j k l, g x i j k l = a i k l := fun i j k l =>
        congrFun (congrFun (congrFun (Grid.flat_word hf j) i) k) l
      exact (e i j k l).trans ((ha i k l).trans (e 0 0 k l).symm)
    intro x
    refine h1 ?_ x (fun _ _ => trivial)
    intro y a _ hf
    apply h2 step2 y
    rw [Grid.second, forall_mem_ofFn_iff]
    intro j i k l
    change g y i j k l = g y 0 j k l
    rw [Grid.flat_word hf i, Grid.flat_word hf 0]
  intro x a ha hf
  have e : ∀ i j k l, g x i j k l = a 0 0 0 := fun i j k l =>
    (congrFun (congrFun (congrFun (Grid.flat_word hf l) i) j) k).trans (ha i j k)
  rcases Grid.flat_count (g x) _ e with he | he
  · simpa [he] using hempty x he
  · rw [he]
    exact hbulk x

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.Grid.first_count
#print axioms XuGap.Sprint22.Grid.second_count
#print axioms XuGap.Sprint22.Grid.third_count
#print axioms XuGap.Sprint22.Grid.fourth_count
#print axioms XuGap.Sprint22.Grid.flat_word
#print axioms XuGap.Sprint22.Grid.flat_count
#print axioms XuGap.Sprint22.heat_occupation
