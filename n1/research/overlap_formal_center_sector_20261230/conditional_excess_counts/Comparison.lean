import Std

namespace Conditioned

def total {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  have add (g h : β → Int) :
      total ys (fun b => g b + h b) = total ys g + total ys h := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      change g y + h y + total ys _ = g y + total ys g + (h y + total ys h)
      rw [ih]
      omega
  induction xs with
  | nil =>
    clear add
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change (0:Int) = 0 + total ys (fun _ => (0:Int))
      change (0:Int) = total ys (fun _ => (0:Int)) at ih
      rw [Int.zero_add, ← ih]
  | cons x xs ih =>
    change total ys (f x) + total xs _ =
      total ys (fun b => f x b + total xs (fun a => f a b))
    rw [ih,add]

theorem scale {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change c*f x + total xs _ = c*(f x + total xs f)
    rw [ih,Int.mul_add]

theorem pairSum {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun a => total xs (fun b => f a * g b)) = total xs f * total xs g := by
  simp only [scale]
  rw [Int.mul_comm (total xs f)]
  rw [← scale]
  exact congrArg (total xs) (funext (fun x => Int.mul_comm _ _))

theorem positive {α : Type} (xs : List α) (f : α → Int) (hf : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_nonneg (hf x (by simp)) (ih (fun y h => hf y (List.mem_cons_of_mem _ h)))

theorem sub {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun a => f a - g a) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x - g x + total xs _ = f x + total xs f - (g x + total xs g)
    rw [ih]
    omega

/- Two separately weighted count laws on one finite field list. -/
theorem crossed {α : Type} (xs : List α) (p q a b : α → Int) :
    total xs (fun x => total xs (fun y => p x * q y * (a x - b y))) =
      total xs (fun x => p x*a x)*total xs q -
      total xs p*total xs (fun y => q y*b y) := by
  rw [← pairSum,← pairSum,← sub]
  apply congrArg (total xs)
  funext x
  rw [← sub]
  apply congrArg (total xs)
  funext y
  rw [Int.mul_sub]
  congr 1 <;> ac_rfl

theorem mirrored {α : Type} (xs : List α) (f : α → α → Int)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, 0 ≤ f x y + f y x) :
    0 ≤ total xs (fun x => total xs (f x)) := by
  have g : 0 ≤ total xs (fun x => total xs (fun y => f x y + f y x)) :=
    positive xs _ (fun x hx => positive xs _ (h x hx))
  have hAdd (a b : α → Int) : total xs (fun x => a x + b x) = total xs a + total xs b := by
    clear h g
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      change a x + b x + total xs _ = a x + total xs a + (b x + total xs b)
      rw [ih]
      omega
  simp only [hAdd] at g
  rw [← swap xs xs f] at g
  omega

/- Hard-space Rayleigh monotonicity (P3) by weighted pair covariance. -/
theorem rayleigh {α : Type} (xs : List α) (w a : α → Int)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (ha : ∀ x ∈ xs, 0 ≤ a x) :
    total xs (fun x => w x*a x)*total xs (fun x => w x*(a x*a x)) ≤
      total xs w*total xs (fun x => w x*(a x*a x)*a x) := by
  have g := crossed xs (fun x => w x*(a x*a x)) w a a
  have h : 0 ≤ total xs (fun x => total xs
      (fun y => w x*(a x*a x)*w y*(a x-a y))) := by
    apply mirrored
    intro x hx y hy
    have e : w x*(a x*a x)*w y*(a x-a y) + w y*(a y*a y)*w x*(a y-a x) =
        w x*w y*((a x*a x-a y*a y)*(a x-a y)) := by
      rw [← Int.neg_sub (a x) (a y), Int.mul_neg, ← Int.sub_eq_add_neg,
          ← Int.sub_mul, ← Int.mul_assoc (w x*w y), Int.mul_sub (w x*w y)]
      congr 2 <;> ac_rfl
    rw [e]
    apply Int.mul_nonneg (Int.mul_nonneg (hw x hx) (hw y hy))
    rcases Int.le_total (a x) (a y) with h|h
    · have z := Int.mul_le_mul_of_nonneg_left h (ha x hx)
      have s := Int.mul_le_mul_of_nonneg_right h (ha y hy)
      rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
    · have z := Int.mul_le_mul_of_nonneg_left h (ha y hy)
      have s := Int.mul_le_mul_of_nonneg_right h (ha x hx)
      exact Int.mul_nonneg (by omega) (by omega)
  rw [g,Int.mul_comm,Int.mul_comm (total xs (fun x => w x*(a x*a x)))] at h
  omega

end Conditioned
