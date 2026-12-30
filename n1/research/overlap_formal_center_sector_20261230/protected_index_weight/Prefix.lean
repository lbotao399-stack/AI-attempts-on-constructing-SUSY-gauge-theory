import Std

/- Log-majorization for the comparison of complementary chiral
   determinants. Input records are signed log values on a common
   integer mesh. They may include negative values. -/
namespace ChiralPrefix

def above (x t : Int) : Int := max (x-t) 0

def cost (t : Int) (xs : List Int) : Int := (xs.map (fun x => above x t)).sum

def partialSum (k : Nat) (xs : List Int) : Int := (xs.take k).sum

def major (xs ys : List Int) : Prop :=
  xs.length = ys.length ∧ ∀ k, k ≤ xs.length → partialSum k xs ≤ partialSum k ys

theorem noCost (xs : List Int) (t : Int) (h : ∀ x ∈ xs, x ≤ t) : cost t xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change above x t + cost t xs = 0
    unfold above
    omega

theorem nonneg (t : Int) (xs : List Int) : 0 ≤ cost t xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    change 0 ≤ above x t + cost t xs
    unfold above
    omega

theorem anyPrefix (t : Int) (xs : List Int) (k : Nat) (h : k ≤ xs.length) :
    partialSum k xs - (k : Int)*t ≤ cost t xs := by
  induction xs generalizing k with
  | nil =>
    have hk : k = 0 := by simpa using h
    subst k
    simp [partialSum,cost]
  | cons x xs ih =>
    cases k with
    | zero => simpa [partialSum] using nonneg t (x::xs)
    | succ k =>
      have hi := ih k (by simpa using h)
      change x + partialSum k xs - ((k+1 : Nat) : Int)*t ≤ above x t + cost t xs
      simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,above]
      omega

theorem activePrefix (t : Int) (xs : List Int) (order : xs.Pairwise (· ≥ ·)) :
    ∃ k ≤ xs.length, cost t xs = partialSum k xs - (k : Int)*t := by
  induction xs with
  | nil => exact ⟨0,by decide,by simp [partialSum,cost]⟩
  | cons x xs ih =>
    have ho := List.pairwise_cons.mp order
    by_cases h : x ≤ t
    · have h0 := noCost (x::xs) t (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h
        · have := ho.1 y hy
          omega)
      exact ⟨0,by omega,by simp [h0,partialSum]⟩
    · obtain ⟨k,hk,he⟩ := ih ho.2
      refine ⟨k+1,by simpa using hk,?_⟩
      change above x t + cost t xs = x + partialSum k xs - ((k+1 : Nat) : Int)*t
      simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,above]
      omega

theorem compare (xs ys : List Int) (order : xs.Pairwise (· ≥ ·))
    (hp : major xs ys) (t : Int) : cost t xs ≤ cost t ys := by
  obtain ⟨k,hk,he⟩ := activePrefix t xs order
  have h1 := hp.2 k hk
  have h2 := anyPrefix t ys k (by rw [← hp.1]; exact hk)
  omega

def bill (weights : List (Int × Nat)) (xs : List Int) : Int :=
  (weights.map (fun p => (p.2 : Int)*cost p.1 xs)).sum

theorem convexCost (xs ys : List Int) (order : xs.Pairwise (· ≥ ·))
    (hp : major xs ys) (weights : List (Int × Nat)) : bill weights xs ≤ bill weights ys := by
  induction weights with
  | nil => exact Int.le_refl _
  | cons p ps ih =>
    simp only [bill,List.map_cons,List.sum_cons]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left
      (compare xs ys order hp p.1) (by omega)) ih

end ChiralPrefix
