import PfaffianAlternation

namespace MajoranaContact

open WardPfaffianContact PfaffianAlternation

/-- Ordered form of the undivided Majorana equation of motion. Put the source
    mode j first; the kinetic row evaluated at any basis mode i contracts against
    the signed two-insertion minors. Singular matrices are included. -/
theorem contractRow {V : Type} [DecidableEq V] (b : V → V → Int)
    (skew : ∀ x y, b x y = - b y x) (n : Nat) (i j : V) (rest : List V)
    (inside : i = j ∨ i ∈ rest) :
    ((rest.zipIdx).map fun (y,k) =>
      ((-1 : Int)^k) * b i y * pf b n (rest.eraseIdx k)).sum =
    if i = j then pf b (n+1) (j :: rest) else 0 := by
  rw [← ordered_expansion]
  by_cases same : i = j
  · simp [same]
  · simp only [same, if_false]
    obtain ⟨pre,suf,h⟩ := List.append_of_mem (inside.resolve_left same)
    subst rest
    exact eval_duplicate _ (pruned_swap b skew (n+1)) (i :: pre) suf i List.mem_cons_self


private theorem frontSign {V : Type} (b : V → V → Int)
    (skew : ∀ x y, b x y = - b y x) (n : Nat) (pre moved : List V)
    (x : V) (tail : List V) :
    pf b n (pre ++ moved ++ x :: tail) =
      (-1 : Int)^moved.length * pf b n (pre ++ x :: (moved ++ tail)) := by
  induction moved generalizing pre with
  | nil => simp
  | cons y ys ih =>
    have slide := ih (pre ++ [y])
    have swap := pruned_swap b skew n pre y x (ys ++ tail)
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at slide
    simp only [List.append_assoc, List.cons_append, List.length_cons, Int.pow_succ]
    rw [slide, swap, Int.mul_neg_one, Int.neg_mul, Int.mul_neg]

/-- First contraction with the physical mode order restored after moving
    the source column from its interior position to the front. -/
def column {V : Type} (b : V → V → Int) (n : Nat) (j : V)
    (pre tail : List V) : Int :=
  let rest := pre ++ tail
  (-1 : Int)^pre.length * ((rest.zipIdx).map fun (y,k) =>
    ((-1 : Int)^k) * b j y * pf b n (rest.eraseIdx k)).sum

theorem column_value {V : Type} [DecidableEq V] (b : V → V → Int)
    (skew : ∀ x y, b x y = - b y x) (n : Nat) (j : V)
    (pre : List V) (x : V) (tail : List V) (inside : j ∈ pre ++ x :: tail) :
    column b n j pre tail =
      if j = x then pf b (n+1) (pre ++ x :: tail) else 0 := by
  have mem : j = x ∨ j ∈ pre ++ tail := by
    simp only [List.mem_append, List.mem_cons] at *
    rcases inside with hp | h | ht
    · exact Or.inr (Or.inl hp)
    · exact Or.inl h
    · exact Or.inr (Or.inr ht)
  simp only [column]
  rw [contractRow b skew n j x _ mem]
  by_cases h : j = x
  · simp only [h, if_true]
    symm
    simpa only [List.nil_append] using frontSign b skew (n+1) [] pre x tail
  · simp [h]

/-- Sum the second Wilson row over every basis position of the same matrix.
    The prefix records the columns already consumed. -/
def rowPair {V : Type} (b : V → V → Int) (n : Nat) (i j : V)
    (pre : List V) : List V → Int
  | [] => 0
  | x :: tail =>
    b i x * column b n j pre tail + rowPair b n i j (pre ++ [x]) tail

private theorem rowPair_tail {V : Type} [DecidableEq V] (b : V → V → Int)
    (skew : ∀ x y, b x y = - b y x) (n : Nat) (i j : V)
    (pre tail : List V) (inside : j ∈ pre ++ tail) (hd : tail.Nodup) :
    rowPair b n i j pre tail =
    if j ∈ tail then b i j * pf b (n+1) (pre ++ tail) else 0 := by
  induction tail generalizing pre with
  | nil => simp [rowPair]
  | cons x tail ih =>
    have next : j ∈ (pre ++ [x]) ++ tail := by
      simpa only [List.append_assoc, List.singleton_append] using inside
    rw [rowPair, column_value b skew n j pre x tail inside,
      ih (pre ++ [x]) next (List.nodup_cons.mp hd).2]
    simp only [List.append_assoc, List.singleton_append]
    by_cases same : j = x
    · subst x
      simp [(List.nodup_cons.mp hd).1]
    · simp [same, List.mem_cons]

/-- In the positive Gaussian exponent convention, the ordered EOM pair
    (Aλ)_i (Aλ)_j has undivided expectation A_ij Pf(A). No inverse is used.
    For a basis of length 2(n+1) the recursion has precisely the physical
    number of pair contractions. -/
theorem doubleEom {V : Type} [DecidableEq V] (b : V → V → Int)
    (skew : ∀ x y, b x y = - b y x) (n : Nat) (i j : V)
    (basis : List V) (inside : j ∈ basis) (hd : basis.Nodup) :
    rowPair b n i j [] basis = b i j * pf b (n+1) basis := by
  simpa [inside] using rowPair_tail b skew n i j [] basis (by simpa using inside) hd

#print axioms contractRow
#print axioms column_value
#print axioms doubleEom

end MajoranaContact
