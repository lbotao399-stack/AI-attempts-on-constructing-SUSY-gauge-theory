import Std

namespace MatchedTilt

variable {α : Type} (xs : List α) (w : α → Int)

def avg (f : α → Int) : Int := (xs.map (fun i => w i * f i)).sum

def mass := avg xs w (fun _ => 1)

theorem add (f g : α → Int) :
    avg xs w (fun x => f x + g x) = avg xs w f + avg xs w g := by
  induction xs with
  | nil => simp [avg]
  | cons x xs ih =>
    change w x * (f x + g x) + avg xs w _ =
      (w x * f x + avg xs w f) + (w x * g x + avg xs w g)
    rw [ih, Int.mul_add]
    omega

theorem sub (f g : α → Int) :
    avg xs w (fun x => f x - g x) = avg xs w f - avg xs w g := by
  induction xs with
  | nil => simp [avg]
  | cons x xs ih =>
    change w x * (f x - g x) + avg xs w _ =
      (w x * f x + avg xs w f) - (w x * g x + avg xs w g)
    rw [ih, Int.mul_sub]
    omega

theorem scale (a : Int) (f : α → Int) :
    avg xs w (fun i => a * f i) = a * avg xs w f := by
  induction xs with
  | nil => simp [avg]
  | cons x xs ih =>
    change w x * (a * f x) + avg xs w _ = a * (w x * f x + avg xs w f)
    rw [ih, Int.mul_add]
    ac_rfl

theorem scaleRight (a : Int) (f : α → Int) :
    avg xs w (fun i => f i * a) = avg xs w f * a := by
  rw [Int.mul_comm _ a, ← scale]
  exact congrArg (avg xs w) (funext fun _ => Int.mul_comm _ _)

theorem constant (a : Int) :
    avg xs w (fun _ => a) = a * mass xs w := by
  unfold mass
  rw [← scale]
  simp

def pair (g : α → α → Int) := avg xs w (fun i => avg xs w (g i))

theorem swap (g : α → α → Int) :
    pair xs w g = pair xs w (fun i j => g j i) := by
  suffices h : ∀ ys : List α,
      avg xs w (fun i => avg ys w (g i)) =
        avg ys w (fun i => avg xs w (fun j => g j i)) by exact h xs
  intro ys
  induction ys with
  | nil =>
    change avg xs w (fun _ => 0) = 0
    rw [constant, Int.zero_mul]
  | cons y ys ih =>
    change avg xs w (fun i => w y * g i y + avg ys w (g i)) =
      w y * avg xs w (fun j => g j y) + avg ys w _
    rw [add, scale, ih]

theorem pairSub (g h : α → α → Int) :
    pair xs w (fun i j => g i j - h i j) = pair xs w g - pair xs w h := by
  unfold pair
  simp only [sub]

theorem exchange (r : α → Int) (g : α → α → Int)
    (anti : ∀ i j, g i j = -(g j i)) :
    pair xs w (fun i j => (r i - r j)*g i j) =
      2 * pair xs w (fun i j => r i*g i j) := by
  simp only [Int.sub_mul, pairSub]
  rw [swap xs w (fun i j => r j * g i j)]
  have h : (fun i j => r i * g j i) = (fun i j => (-1) * (r i * g i j)) := by
    funext i j
    rw [anti j i, Int.mul_neg, Int.neg_one_mul]
  rw [h]
  unfold pair
  simp only [scale]
  omega

def covariance (r f : α → Int) :=
  mass xs w * avg xs w (fun i => r i * f i) - avg xs w r * avg xs w f

theorem replicate (r f : α → Int) :
    pair xs w (fun i j => (r i - r j)*(f i - f j)) =
      2 * covariance xs w r f := by
  rw [exchange xs w r (fun i j => f i - f j) (by intro i j; change f i - f j = -(f j - f i); omega)]
  unfold pair covariance
  simp only [Int.mul_sub, sub, constant, scale, scaleRight]
  rw [Int.mul_comm (mass xs w)]

theorem slope (r : α → Int) (q : Int) :
    2 * (mass xs w * avg xs w (fun i => r i*(r i-q)) +
      q * (mass xs w * avg xs w r) - avg xs w r * avg xs w r) =
      pair xs w (fun i j => (r i - r j)*(r i-r j)) := by
  rw [replicate]
  unfold covariance
  simp only [Int.mul_sub, sub, scaleRight]
  rw [show mass xs w * (avg xs w r * q) = q * (mass xs w * avg xs w r) by ac_rfl]
  omega

theorem positive (g : α → Int)
    (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ avg xs w g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    exact Int.add_nonneg (Int.mul_nonneg (hw i) (hg i)) ih

theorem sqNonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -z := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

theorem lower (r : α → Int) (q : Int) (hw : ∀ i, 0 ≤ w i) :
    avg xs w r * avg xs w r ≤
    mass xs w * avg xs w (fun i => r i*(r i-q)) +
      q * (mass xs w * avg xs w r) := by
  have h : 0 ≤ pair xs w (fun i j => (r i - r j)*(r i-r j)) :=
    positive xs w _ hw (fun i => positive xs w _ hw fun j => sqNonneg _)
  rw [← slope xs w r q] at h
  omega

end MatchedTilt
