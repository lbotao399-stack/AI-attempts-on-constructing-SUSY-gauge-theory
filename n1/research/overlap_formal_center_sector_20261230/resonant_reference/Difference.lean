import Std

/-! Finite identities for (7), (9) and grouping the terms in (14).
Integer values permit exact tests after clearing denominators. -/
namespace Resonant.Difference

def twiceInverse (n : Nat) (f : Nat → Int) (i : Nat) : Int :=
  2 * ((List.range i).map f).sum - ((List.range n).map f).sum

theorem sum_one (l : List Int) (a : Int) : (l ++ [a]).sum = l.sum + a := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

theorem forward (n : Nat) (f : Nat → Int) (i : Nat) :
    twiceInverse n f (i+1) - twiceInverse n f i = 2 * f i := by
  simp only [twiceInverse, List.range_succ, List.map_append, sum_one,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem anti (n : Nat) (f : Nat → Int) :
    twiceInverse n f n = -twiceInverse n f 0 := by
  simp only [twiceInverse, List.range_zero, List.map_nil, List.sum_nil]
  omega

theorem unique_inverse (n : Nat) (f g : Nat → Int)
    (hf : ∀ i, i < n → g (i+1) - g i = 2 * f i) (ha : g n = -g 0) :
    ∀ i, i ≤ n → g i = twiceInverse n f i := by
  have h : ∀ i, i ≤ n → g i - twiceInverse n f i = g 0 - twiceInverse n f 0 := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      have h1 := hf i (by omega)
      have h2 := ih (by omega)
      have h3 := forward n f i
      omega
  have h1 := h n (by omega)
  have h2 := anti n f
  intro i hi
  have h3 := h i hi
  omega

/-- A shorter arc containing all of f, followed by one containing all of g.
The hypotheses allow intervening sites with both values zero. -/
theorem ordered_pair (n : Nat) (f g : Nat → Int) (a b : Nat)
    (ha : ((List.range a).map g).sum = 0)
    (hb : ((List.range b).map f).sum = ((List.range n).map f).sum) :
    twiceInverse n g a = -((List.range n).map g).sum ∧
    twiceInverse n f b = ((List.range n).map f).sum := by
  unfold twiceInverse
  omega

abbrev Cube := Nat → Bool
abbrev Fn := Cube → Int

def put (x : Cube) (i : Nat) (v : Bool) : Cube :=
  fun j => if i = j then v else x j

def delta (i : Nat) (F : Fn) : Fn := fun x => F (put x i true) - F (put x i false)

def mixed : List Nat → Fn → Fn
  | [], F => F
  | i :: js, F => delta i (mixed js F)

theorem put_swap (x : Cube) (i j : Nat) (a b : Bool) (h : i ≠ j) :
    put (put x i a) j b = put (put x j b) i a := by
  funext k
  unfold put
  split <;> split <;> first | rfl | omega

theorem delta_swap (F : Fn) (i j : Nat) : delta i (delta j F) = delta j (delta i F) := by
  by_cases h : i = j
  · rw [h]
  funext x
  simp only [delta, put_swap x i j _ _ h]
  omega

theorem mixed_perm (F : Fn) (xs ys : List Nat) (h : xs.Perm ys) :
    mixed xs F = mixed ys F := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [mixed, ih]
  | swap i j is => exact delta_swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def misses (F : Fn) (is : List Nat) :=
  ∀ i ∈ is, ∀ x v, F (put x i v) = F x

theorem factor_out (F G : Fn) (js : List Nat) (h : misses F js) :
    mixed js (fun x => F x * G x) = fun x => F x * mixed js G x := by
  induction js with
  | nil => rfl
  | cons i is ih =>
    have hi : ∀ x v, F (put x i v) = F x := h i (by simp)
    have hr : misses F is := fun j hj => h j (by simp [hj])
    funext x
    simp only [mixed, ih hr, delta, hi, Int.mul_sub]

theorem split_mixed (F G : Fn) (xs seen missing : List Nat)
    (hp : xs.Perm (seen ++ missing)) (h : misses F missing) :
    mixed xs (fun x => F x * G x) =
      mixed seen (fun x => F x * mixed missing G x) := by
  rw [mixed_perm _ _ _ hp]
  clear hp
  induction seen with
  | nil => exact factor_out F G missing h
  | cons i qs ih => simp only [List.cons_append, mixed, ih]

theorem misses_mul (F G : Fn) (js : List Nat) (a : misses F js) (b : misses G js) :
    misses (fun x => F x * G x) js := by
  intro i hi x v
  change F (put x i v) * G (put x i v) = F x * G x
  rw [a i hi, b i hi]

def absolute : List Nat → Fn → Cube → Nat
  | [], F, x => (F x).natAbs
  | i :: js, F, x => absolute js F (put x i true) + absolute js F (put x i false)

theorem triangle (F : Fn) (xs : List Nat) (x : Cube) :
    (mixed xs F x).natAbs ≤ absolute xs F x := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [mixed, absolute, delta]
    have h1 := ih (put x i true)
    have h2 := ih (put x i false)
    omega

theorem cube_bound (F : Fn) (xs : List Nat) (M : Nat)
    (h : ∀ x, (F x).natAbs ≤ M) (x : Cube) :
    (mixed xs F x).natAbs ≤ 2^xs.length * M := by
  induction xs generalizing x with
  | nil => simpa [mixed] using h x
  | cons i is ih =>
    have h1 := ih (put x i true)
    have h2 := ih (put x i false)
    simp only [mixed, delta, List.length_cons, Nat.pow_succ, Nat.mul_right_comm _ 2 M]
    omega

theorem missing_cost (F G : Fn) (xs seen missing : List Nat) (M T : Nat)
    (hp : xs.Perm (seen ++ missing)) (h : misses F missing)
    (hf : ∀ x, (F x).natAbs ≤ M) (hg : ∀ x, (mixed missing G x).natAbs ≤ T)
    (x : Cube) :
    (mixed xs (fun y => F y * G y) x).natAbs ≤ 2^seen.length * (M*T) := by
  rw [split_mixed F G xs seen missing hp h]
  apply cube_bound
  intro y
  simp only [Int.natAbs_mul]
  exact Nat.mul_le_mul (hf y) (hg y)

def bit (x : Cube) (i : Nat) : Int := if x i then 1 else 0
def signal (a : Int) (x : Cube) : Int :=
  a * ((bit x 0 + bit x 1) * (bit x 2 + bit x 3))^2

theorem signal_difference (a : Int) (x : Cube) :
    mixed [0,1,2,3] (signal a) x = 4 * a := by
  simp [mixed, delta, signal, bit, put, Int.pow_succ]
  omega

theorem signal_margin (G : Fn) (a : Int) (x : Cube)
    (h : (mixed [0,1,2,3] G x - mixed [0,1,2,3] (signal a) x).natAbs ≤
      2 * a.natAbs) :
    2 * a.natAbs ≤ absolute [0,1,2,3] G x := by
  rw [signal_difference] at h
  have ht := triangle G [0,1,2,3] x
  omega

end Resonant.Difference
