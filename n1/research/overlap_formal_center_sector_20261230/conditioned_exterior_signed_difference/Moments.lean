import Std

namespace SignedMoments

variable {α : Type}

def total (s : List α) (f : α → Int) := (s.map f).sum

theorem plus (s : List α) (f g : α → Int) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    change f a + g a + total s _ = f a + total s f + (g a + total s g)
    rw [ih]
    omega

theorem times (s : List α) (f : α → Int) (a : Int) :
    total s (fun i => a * f i) = a * total s f := by
  induction s with
  | nil => simp [total]
  | cons x s ih =>
    change a * f x + total s _ = a * (f x + total s f)
    rw [ih,Int.mul_add]

theorem right (s : List α) (f : α → Int) (a : Int) :
    total s (fun i => f i * a) = total s f * a := by
  rw [Int.mul_comm _ a, ← times]
  exact congrArg (total s) (funext fun _ => Int.mul_comm _ _)

theorem diff (s : List α) (f g : α → Int) :
    total s (fun i => f i - g i) = total s f - total s g := by
  induction s with
  | nil => simp [total]
  | cons x s ih =>
    change f x - g x + total s _ = f x + total s f - (g x + total s g)
    rw [ih]
    omega

def two (s : List α) (f : α → α → Int) := total s (fun i => total s (f i))

theorem separable (s : List α) (p q : α → Int) :
    two s (fun i j => p i*q j) = total s p * total s q := by
  simp only [two,times,right]

theorem minus (s : List α) (u v : α → α → Int) :
    two s (fun i j => u i j - v i j) = two s u - two s v := by
  simp only [two,diff]

def det (s : List α) (p q a f : α → Int) :=
  total s (fun i => p i * a i * f i) * total s q -
  total s (fun i => p i * f i) * total s (fun i => q i * a i)

theorem factor (s : List α) (p q a f : α → Int) :
    two s (fun i j => p i*q j*((a i-a j)*(f i-f j))) =
    det s p q a f + det s q p a f := by
  have point (i j : α) :
      p i*q j*((a i-a j)*(f i-f j)) =
       ((p i*a i*f i)*q j - (p i*f i)*(q j*a j)) -
       ((p i*a i)*(q j*f j) - p i*(q j*a j*f j)) := by
    rw [Int.mul_sub,Int.sub_mul,Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_sub]
    congr 2 <;> ac_rfl
  simp only [point, minus, separable, det]
  rw [Int.mul_comm (total s (fun i => q i*a i*f i)),
      Int.mul_comm (total s (fun i => q i*f i))]
  omega

theorem centered (s : List α) (p a f : α → Int) (c : Int) :
    det s p p a (fun i => f i + c) = det s p p a f := by
  unfold det
  simp only [Int.mul_add, plus, right, Int.add_mul]
  rw [show total s (fun i => p i*a i)*c*total s p =
           total s p*c*total s (fun i => p i*a i) by ac_rfl]
  omega

theorem tilt (s : List α) (p a f : α → Int) :
    total s (fun i => (p i*a i)*f i) * total s p -
      total s (fun i => p i*f i) * total s (fun i => p i*a i) =
      det s p p a f := rfl

theorem mixture (a b x y : Int) :
    2 * (a*x+b*y) - (a+b)*(x+y) = (b-a)*(y-x) := by
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  omega

theorem powerCenter (k d q u : Int) :
    d * (q * (k-u)) - q*k*(d-q*u) = q*u*(q*k-d) := by
  simp only [Int.mul_sub]
  rw [Int.mul_comm d (q*k), Int.mul_comm (q*k) (q*u), Int.mul_comm d (q*u)]
  omega

end SignedMoments
