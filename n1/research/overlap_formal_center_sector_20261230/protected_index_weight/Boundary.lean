import Std

namespace ChargeBoundary

/- A side record specifies whether each adjacent cube is in R, and
   carries a signed value, measured on a common mesh. -/
structure Face where
  left : Bool
  right : Bool
  value : Int

def exposed (p : Face) := p.left != p.right

def leftValue (p : Face) : Int := if p.left then p.value else 0

def rightValue (p : Face) : Int := if p.right then p.value else 0

def outward (p : Face) : Int := if p.left then p.value else -p.value

theorem cancel (fs : List Face) :
    (fs.map leftValue).sum - (fs.map rightValue).sum =
      ((fs.filter exposed).map outward).sum := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨l,r,v⟩ := p
    cases l <;> cases r <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,
        exposed,leftValue,rightValue] <;> simp [outward] <;> omega

def squares (xs : List Int) : Int := (xs.map (fun x => x*x)).sum

theorem young (x y : Int) : x*y+y*x ≤ x*x+y*y := by
  have h : 0 ≤ (x-y)*(x-y) := by
    rcases Int.le_total 0 (x-y) with h|h
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(x-y) := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
  omega

theorem row (x : Int) (ys : List Int) :
    x*ys.sum + ys.sum*x ≤ (ys.length : Int)*(x*x) + squares ys := by
  induction ys with
  | nil => simp [squares]
  | cons y ys ih =>
    have hy := young x y
    change x*(y + ys.sum) + (y + ys.sum)*x ≤
      ((ys.length+1 : Nat) : Int)*(x*x) + (y*y + squares ys)
    simp only [Int.mul_add, Int.add_mul, Int.natCast_add,
      Int.natCast_one,Int.one_mul]
    omega

theorem cauchy (xs : List Int) :
    xs.sum*xs.sum ≤ (xs.length : Int)*squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have hr := row x xs
    change (x+xs.sum)*(x+xs.sum) ≤
      ((xs.length+1 : Nat) : Int)*(x*x + squares xs)
    simp only [Int.mul_add,Int.add_mul,Int.natCast_add,
      Int.natCast_one,Int.one_mul]
    omega

/- Only exposed sides count, regardless of internal multiplicity. -/
theorem bound (fs : List Face) (change : Int)
    (incidence : change = (fs.map leftValue).sum - (fs.map rightValue).sum) :
    change*change ≤ ((fs.filter exposed).length : Int)*
          squares ((fs.filter exposed).map outward) := by
  rw [incidence,cancel]
  simpa only [List.length_map] using cauchy ((fs.filter exposed).map outward)

end ChargeBoundary
