import Std

/-!
An additive Lie component on a finite list of oriented edges. A held edge
has zero velocity. The gradient convention is target minus source.
The test potentials are integer valued. Vertex labels may already identify
several endpoints, for example by a cell map. Repeated edges are counted.
-/

namespace OddCut

structure Edge (V : Type) where
  src : V
  dst : V
  held : Bool

variable {V : Type}

def grad (f : V → Int) (e : Edge V) : Int := f e.dst - f e.src

def velocity (f : V → Int) (e : Edge V) : Int :=
  if e.held then 0 else grad f e

def circulation (f : V → Int) (es : List (Edge V)) : Int :=
  (es.map (velocity f)).sum

def removed (f : V → Int) (es : List (Edge V)) : Int :=
  (es.map (fun e => if e.held then grad f e else 0)).sum

theorem split_circulation (f : V → Int) (es : List (Edge V)) :
    circulation f es + removed f es = (es.map (grad f)).sum := by
  induction es with
  | nil => simp [circulation, removed]
  | cons e es ih =>
    have he : velocity f e + (if e.held then grad f e else 0) = grad f e := by
      unfold velocity
      split <;> omega
    simp only [circulation, removed, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Each step gives a target and its hold bit. -/
def walk (x : V) : List (V × Bool) → List (Edge V)
  | [] => []
  | (y,h) :: t => ⟨x,y,h⟩ :: walk y t

def lastVertex (x : V) : List (V × Bool) → V
  | [] => x
  | (y,_) :: t => lastVertex y t

theorem telescope (f : V → Int) (x : V) (ys : List (V × Bool)) :
    ((walk x ys).map (grad f)).sum = f (lastVertex x ys) - f x := by
  induction ys generalizing x with
  | nil => simp [walk, lastVertex]
  | cons p ys ih =>
    rcases p with ⟨y,h⟩
    simp only [walk, lastVertex, List.map_cons, List.sum_cons, ih y]
    unfold grad
    dsimp
    omega

theorem closed_cut (f : V → Int) (x : V) (ys : List (V × Bool))
    (h : lastVertex x ys = x) :
    circulation f (walk x ys) = -removed f (walk x ys) := by
  have hs := split_circulation f (walk x ys)
  rw [telescope, h] at hs
  omega

section

variable [DecidableEq V]

/-- Sum once per distinct vertex, irrespective of multiplicity in the list. -/
def once (g : V → Int) : List V → Int
  | [] => 0
  | x :: xs => if x ∈ xs then once g xs else g x + once g xs

theorem once_zero (vs : List V) : once (fun _ => 0) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [once, ih]

theorem once_add (g h : V → Int) (vs : List V) :
    once (fun v => g v + h v) vs = once g vs + once h vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [once, ih]
    split <;> omega

theorem once_sub (g h : V → Int) (vs : List V) :
    once (fun v => g v - h v) vs = once g vs - once h vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [once, ih]
    split <;> omega

def point (v x : V) : Int := if x = v then 1 else 0

theorem once_point (f : V → Int) (v : V) (vs : List V) :
    once (fun x => f x * point x v) vs = if v ∈ vs then f v else 0 := by
  induction vs with
  | nil => simp [once]
  | cons x xs ih =>
    by_cases hx : x = v
    · subst x
      simp only [once, ih]
      by_cases hv : v ∈ xs <;> simp [hv, point]
    · have hv := Ne.symm hx
      simp only [once, ih]
      simp [point, hv]

/-- Signed incidence of one retained edge at v. -/
def incidence (v : V) (e : Edge V) : Int :=
  if e.held then 0 else point v e.dst - point v e.src

def boundary (v : V) (es : List (Edge V)) : Int :=
  (es.map (incidence v)).sum

theorem edge_pairing (f : V → Int) (e : Edge V) (vs : List V)
    (hs : e.src ∈ vs) (hd : e.dst ∈ vs) :
    once (fun v => f v * incidence v e) vs = velocity f e := by
  by_cases hh : e.held = true
  · simp [incidence, hh, velocity, once_zero]
  · simp [incidence, velocity, hh, Int.mul_sub, grad]
    rw [once_sub, once_point, once_point, if_pos hd, if_pos hs]

theorem circulation_pairing (f : V → Int) (es : List (Edge V)) (vs : List V)
    (hc : ∀ e ∈ es, e.src ∈ vs ∧ e.dst ∈ vs) :
    circulation f es = once (fun v => f v * boundary v es) vs := by
  induction es with
  | nil => simp [circulation, boundary, once_zero]
  | cons e es ih =>
    rw [List.forall_mem_cons] at hc
    specialize ih hc.2
    have he := edge_pairing f e vs hc.1.1 hc.1.2
    simp only [circulation, boundary, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [once_add, he, ih]

theorem boundary_test (x : V) (es : List (Edge V)) :
    circulation (point x) es = boundary x es := by
  rfl

theorem vanishes_iff_balanced (es : List (Edge V)) :
    (∀ f : V → Int, circulation f es = 0) ↔ ∀ v, boundary v es = 0 := by
  constructor
  · intro h v
    exact h (point v)
  · intro h f
    let vs := es.flatMap (fun e => [e.src, e.dst])
    have hc : ∀ e ∈ es, e.src ∈ vs ∧ e.dst ∈ vs := by
      intro e he
      exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩,
        List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
    rw [circulation_pairing f es vs hc]
    simp [h, once_zero]

end

/-- Four ordered vertices a,b,c,d. The last edge goes back to a. -/
def square (a b c d : V) (i j k l : Bool) : List (Edge V) :=
  [⟨a,b,i⟩, ⟨b,c,j⟩, ⟨c,d,k⟩, ⟨d,a,l⟩]

theorem square_boundary (f : V → Int) (a b c d : V) (i j k l : Bool) :
    circulation f (square a b c d i j k l) =
      (if i then f a - f b else 0) + (if j then f b - f c else 0) +
      (if k then f c - f d else 0) + (if l then f d - f a else 0) := by
  simp only [square, circulation, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, velocity, grad]
  cases i <;> cases j <;> cases k <;> cases l <;> simp <;> omega

/-- Distinct vertices with unrestricted potentials detect every nonconstant mask. -/
theorem square_vanishes_iff_constant (i j k l : Bool) :
    (∀ f : Fin 4 → Int, circulation f (square 0 1 2 3 i j k l) = 0) ↔
      i = j ∧ j = k ∧ k = l := by
  constructor
  · intro h
    have hi := h (point 1)
    have hj := h (point 2)
    have hk := h (point 3)
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [square_boundary, point] at hi hj hk ⊢
  · rintro ⟨rfl,rfl,rfl⟩ f
    rw [square_boundary]
    split <;> omega

/-- Cell projection identifies vertices a,d and b,c. The two internal
edges have zero velocity for every cell potential and either hold bit. -/
def cells (i j k l : Bool) := square false true true false i j k l

theorem cell_curl (f : Bool → Int) (i j k l : Bool) :
    circulation f (cells i j k l) =
      (if i then f false - f true else 0) +
      (if k then f true - f false else 0) := by
  simp [cells, square_boundary]

theorem equal_crossings (f : Bool → Int) (i j l : Bool) :
    circulation f (cells i j i l) = 0 := by
  rw [cell_curl]
  split <;> omega

theorem one_hold (j l : Bool) :
    circulation (point true) (cells true j false l) = -1 ∧
    circulation (point true) (cells false j true l) = 1 := by
  simp [cell_curl, point]

theorem cell_vanishes_iff (i j k l : Bool) :
    (∀ f : Bool → Int, circulation f (cells i j k l) = 0) ↔ i = k := by
  constructor
  · intro h
    specialize h (point true)
    cases i <;> cases k <;> simp [cell_curl, point] at h ⊢
  · rintro rfl f
    exact equal_crossings f _ _ _

end OddCut
