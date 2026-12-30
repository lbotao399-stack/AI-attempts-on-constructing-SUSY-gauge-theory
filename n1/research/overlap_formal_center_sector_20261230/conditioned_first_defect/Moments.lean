import Std

namespace LinkMoments

def total {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum

theorem add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x + g x + total xs _ = (f x + total xs f) + (g x + total xs g)
    rw [ih]
    omega

theorem scale {α : Type} (xs : List α) (f : α → Int) (w : Int) :
    total xs (fun x => w*f x) = w*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change w*f x + total xs _ = w*(f x + total xs f)
    rw [ih,Int.mul_add]

variable {α : Type} (xs : List α) (w : α → Int)
def mean (y : α → Int) := total xs (fun i => w i*y i)

def covar (y z : α → Int) :=
  total xs w * mean xs w (fun i => y i*z i) - mean xs w y * mean xs w z

def twice (y a : α → Int) :=
  covar xs w y y - total xs w * mean xs w a

theorem linear (y z : α → Int) :
    mean xs w (fun i => y i + z i) = mean xs w y + mean xs w z := by
  simp only [mean,Int.mul_add,add]

theorem mixed (y z a b : α → Int) :
    twice xs w (fun i => y i + z i) (fun i => a i + b i) =
      twice xs w y a + twice xs w z b + 2 * covar xs w y z := by
  have swap : mean xs w (fun i => z i * y i) = mean xs w (fun i => y i * z i) :=
    congrArg (mean xs w) (funext (fun i => Int.mul_comm _ _))
  unfold twice covar
  simp only [Int.add_mul,Int.mul_add,linear,swap]
  rw [Int.mul_comm (mean xs w z) (mean xs w y)]
  omega

theorem monotone (f g : α → Int) (hw : ∀ i ∈ xs, 0 ≤ w i)
    (h : ∀ i ∈ xs, f i ≤ g i) :
    mean xs w f ≤ mean xs w g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    have h1 := Int.mul_le_mul_of_nonneg_left (h i (by simp)) (hw i (by simp))
    have h2 := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
                  (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact Int.add_le_add h1 h2

theorem pairBound (h b : α → Int) (d : Int) (hw : ∀ i ∈ xs, 0 ≤ w i)
    (hp : ∀ i ∈ xs, h i * (h i - 1) ≤ d * h i + b i) :
    mean xs w (fun i => h i*h i) ≤ (1+d)*mean xs w h + mean xs w b := by
  have e : (1+d)*mean xs w h = mean xs w (fun i => (1+d)*h i) := by
    unfold mean
    rw [← scale]
    exact congrArg (total xs) (funext (fun i => by ac_rfl))
  rw [e,← linear]
  apply monotone _ _ _ _ hw
  intro i hi
  have u := hp i hi
  rw [Int.mul_sub,Int.mul_one] at u
  rw [Int.add_mul,Int.one_mul]
  omega


structure Mode where
  p : Int
  q : Int
  a : Int
  b : Int

def correction (v : Mode) := v.q*v.a-v.p*v.b

def cost (v : Mode) :=
  max (v.q*v.a) (-(v.q*v.a)) + max (v.p*v.b) (-(v.p*v.b))

theorem modes (ps : List Mode) :
    -(total ps cost) ≤ total ps correction ∧
    total ps correction ≤ total ps cost := by
  induction ps with
  | nil => simp [total]
  | cons v ps ih =>
    change -(cost v + total ps cost) ≤ correction v + total ps correction ∧
      correction v + total ps correction ≤ cost v + total ps cost
    unfold cost correction at *
    omega

theorem isolate (a b : Int) (low high : List Mode) :
    let q := total (Mode.mk 1 1 a b :: (low ++ high)) correction - total low correction
    a-b-total high cost ≤ q ∧ q ≤ a-b+total high cost := by
  have h := modes high
  have ap : total (low ++ high) correction = total low correction + total high correction := by
    induction low with
    | nil => simp [total]
    | cons i rest ih =>
      change correction i + total (rest ++ high) correction = (correction i + total rest correction) + total high correction
      rw [ih,Int.add_assoc]
  change a-b-total high cost ≤ correction ⟨1,1,a,b⟩ + total (low ++ high) correction - total low correction ∧
    correction ⟨1,1,a,b⟩ + total (low ++ high) correction - total low correction ≤ a-b+total high cost
  rw [ap]
  have e : correction ⟨1,1,a,b⟩ = a-b := by simp [correction]
  rw [e]
  omega

end LinkMoments
