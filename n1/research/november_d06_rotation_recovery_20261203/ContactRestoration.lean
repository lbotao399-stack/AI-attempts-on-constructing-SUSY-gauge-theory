import Lean

/-!
Exact two-slot finite-part bookkeeping for (D2), (D3) and (D6).
X is the base position, Z the relative position, J the (component,
multi-index) label. Signed integer coefficients and arbitrary linear
readings are used; neither positivity nor an inverse enters.
-/
namespace ContactRestoration

structure Reading (S : Type) where
  eval : (S → Int) → Int
  zero : eval (fun _ => 0) = 0
  add : ∀ a b, eval (fun s => a s + b s) = eval a + eval b
  scale : ∀ (c : Int) h, eval (fun s => c * h s) = c * eval h

private theorem read_sub {S : Type} (E : Reading S) (f g : S → Int) :
    E.eval (fun s => f s - g s) = E.eval f - E.eval g := by
  have eq : f = fun s => (f s-g s) + g s := by funext s; omega
  have h := congrArg E.eval eq
  rw [E.add] at h
  omega

/-- Arbitrary finite signed lattice quadrature is an instance. The weights
    may include a signed kernel and both stencil orientations. -/
def weighted {S : Type} (xs : List S) (weight : S → Int) : Reading S where
  eval f := (xs.map (fun x => weight x * f x)).sum
  zero := by induction xs with
             | nil => rfl
             | cons x xs ih => simp at *; exact ih
  add f g := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Int.mul_add]; omega
  scale c h := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
      congr 1
      ac_rfl

private def terms {J : Type} (js : List J) (f : J → Int) : Int :=
  (js.map f).sum

private theorem terms_append {J : Type} (l h : List J) (f : J → Int) :
    terms (l++h) f = terms l f + terms h f := by
  induction l with
  | nil => simp [terms]
  | cons j l ih => simp [terms] at *; omega

/-- Pair one diagonal jet reading with each relative-coordinate basis
    function. In the application basis includes θ and the multi-factorial. -/
def jetPolynomial {J X Z : Type} (js : List J) (basis : J → Z → Int)
    (jet : X → J → Int) (x : X) (z : Z) : Int :=
  terms js (fun j => jet x j * basis j z)

def moments {J X : Type} (js : List J) (jet c : X → J → Int) (x : X) : Int :=
  terms js (fun j => jet x j * c x j)

private theorem relative_moments {J X Z : Type} (js : List J) (R : X → Reading Z)
    (basis : J → Z → Int) (jet : X → J → Int) (x : X) :
    (R x).eval (jetPolynomial js basis jet x) =
    moments js jet (fun x j => (R x).eval (basis j)) x := by
  induction js with
  | nil => exact (R x).zero
  | cons j js ih =>
    change (R x).eval (fun z => jet x j * basis j z + jetPolynomial js basis jet x z) =
      jet x j * (R x).eval (basis j) + _
    rw [(R x).add, (R x).scale, ih]
    rfl

def raw {X Z : Type} (E : Reading X) (R : X → Reading Z) (F : X → Z → Int) : Int :=
  E.eval (fun x => (R x).eval (F x))

def subtracted {J X Z : Type} (E : Reading X) (R : X → Reading Z) (F : X → Z → Int)
    (basis : J → Z → Int) (jet : X → J → Int) (js : List J) : Int :=
  raw E R (fun x z => F x z - jetPolynomial js basis jet x z)

/-- The raw-minus-subtracted reading equals the diagonal jet paired with
    its actual relative moments (D3), including mixed components and any
    signed regularized relative kernels. -/
theorem contactMoments {J X Z : Type} (E : Reading X) (R : X → Reading Z)
    (F : X → Z → Int) (basis : J → Z → Int) (jet : X → J → Int) (js : List J) :
    raw E R F - subtracted E R F basis jet js =
    E.eval (moments js jet (fun x j => (R x).eval (basis j))) := by
  unfold raw subtracted
  unfold raw
  simp only [read_sub, relative_moments]
  omega

private theorem extendedOrders {J X Z : Type} (E : Reading X) (R : X → Reading Z)
    (F : X → Z → Int) (basis : J → Z → Int) (jet : X → J → Int)
    (low high : List J) :
    subtracted E R F basis jet low - subtracted E R F basis jet (low++high) =
    E.eval (moments high jet (fun x j => (R x).eval (basis j))) := by
  have hLow := contactMoments E R F basis jet low
  have hAll := contactMoments E R F basis jet (low++high)
  have split (c : X → J → Int) : moments (low++high) jet c =
      fun x => moments low jet c x + moments high jet c x := by
    funext x
    exact terms_append low high (fun j => jet x j * c x j)
  rw [split, E.add] at hAll
  omega

/-- Replacing the excess subtractions by reference moments leaves exactly
    the signed difference of the excess local coefficients. This is the
    finite-cutoff higher-contact formula below (D6). -/
theorem restoredMinusMinimal {J X Z : Type} (E : Reading X) (R : X → Reading Z)
    (F : X → Z → Int) (basis : J → Z → Int) (jet ref : X → J → Int)
    (low high : List J) :
    subtracted E R F basis jet (low++high) + E.eval (moments high jet ref)
      - subtracted E R F basis jet low =
    E.eval (fun x => terms high (fun j => jet x j * (ref x j-(R x).eval (basis j)))) := by
  have h := extendedOrders E R F basis jet low high
  have diff (x : X) :
      terms high (fun j => jet x j * (ref x j - (R x).eval (basis j))) =
      moments high jet ref x - moments high jet (fun x j => (R x).eval (basis j)) x := by
    clear h
    induction high with
    | nil => rfl
    | cons j tail ih =>
      change jet x j * (ref x j - (R x).eval (basis j)) +
        terms tail (fun i => jet x i * (ref x i - (R x).eval (basis i))) =
        (jet x j * ref x j + moments tail jet ref x) -
        (jet x j * (R x).eval (basis j) + moments tail jet (fun u i => (R u).eval (basis i)) x)
      rw [ih, Int.mul_sub]
      omega
  simp only [diff, read_sub]
  omega

/-- With the reference high moments restored, the entire comparison
    error splits into the oversubtracted pair error and a quadrature
    error of smooth base-position jets, even with different outer readings. -/
theorem improvementError {J X Z : Type} (En Ec : Reading X) (Rn Rc : X → Reading Z)
    (F : X → Z → Int) (basis : J → Z → Int) (jet : X → J → Int)
    (low high : List J) :
    let h := moments high jet (fun x j => (Rc x).eval (basis j))
    subtracted En Rn F basis jet (low++high) + En.eval h - subtracted Ec Rc F basis jet low =
      (subtracted En Rn F basis jet (low++high) - subtracted Ec Rc F basis jet (low++high))
      + (En.eval h - Ec.eval h) := by
  dsimp only
  have h := extendedOrders Ec Rc F basis jet low high
  omega

#print axioms weighted
#print axioms contactMoments
#print axioms restoredMinusMinimal
#print axioms improvementError

end ContactRestoration
