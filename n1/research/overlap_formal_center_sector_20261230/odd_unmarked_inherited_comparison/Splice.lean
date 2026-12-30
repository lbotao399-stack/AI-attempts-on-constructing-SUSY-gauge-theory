import Geometry

/-! Finite dependence at a shared chart. The two coefficient arrays are
compared after transporting their argument lists. A primitive can represent
any complete local tuple, including the entire flag query on an entry. -/
namespace InheritedSplice
open InheritedGeometry

variable {ι κ V : Type}

/-- Local operations are fixed maps on corresponding arguments. A choice of
quadrature, Wick word, or face assignment is part of the common label. -/
inductive Form (ι κ V : Type) where
  | old (i : ι)
  | here (k : κ)
  | unary (f : V → V) (x : Form ι κ V)
  | binary (g : V → V → V) (x y : Form ι κ V)

def eval (a : ι → V) (b : κ → V) : Form ι κ V → V
  | .old i => a i
  | .here k => b k
  | .unary f x => f (eval a b x)
  | .binary g x y => g (eval a b x) (eval a b y)

def span (L : Int) (F : ι → Region) (G : κ → Region) : Form ι κ V → Region
  | .old i => fun p => ∃ x, F i x ∧ p = parent L x
  | .here k => G k
  | .unary _ x => span L F G x
  | .binary _ x y => fun p => span L F G x p ∨ span L F G y p

def Agree {α : Type} (r : Int) (X : α → Region) (a b : α → V) : Prop :=
  ∀ i, Small r (X i) → a i = b i

theorem form_eq {L r : Int} (hl : 0 < L) {F : ι → Region} {G : κ → Region}
    {a a' : ι → V} {b b' : κ → V} (fine : Agree (L*r) F a a')
    (localData : Agree r G b b') (t : Form ι κ V)
    (s : Small r (span L F G t)) : eval a b t = eval a' b' t := by
  induction t with
  | old i =>
    exact fine i (childSmall hl (fun x hx => ⟨x,hx,rfl⟩) s)
  | here k => exact localData k s
  | unary f _ ih => exact congrArg f (ih s)
  | binary g x y hx hy =>
    have left : Small r (span L F G x) :=
      subsetSmall (fun _ h => Or.inl h) s
    have right : Small r (span L F G y) :=
      subsetSmall (fun _ h => Or.inr h) s
    simp only [eval, hx left, hy right]

theorem compare {L r : Int} (hl : 0 < L) {F : ι → Region} {G : κ → Region}
    {a a' : ι → V} {b b' : κ → V} (fine : Agree (L*r) F a a')
    (localData : Agree r G b b') {α : Type} (t : α → Form ι κ V)
    (Y : α → Region)
    (kept : ∀ j p, span L F G (t j) p → Y j p) :
    Agree r Y (fun j => eval a b (t j)) (fun j => eval a' b' (t j)) :=
  fun j s => form_eq hl fine localData (t j) (subsetSmall (kept j) s)

theorem noFeedback {r : Int} {X : ι → Region} {a a' : ι → V}
    (h : Agree r X a a') (i : ι) (diff : a i ≠ a' i) : Inherited r (X i) :=
  .born fun s => diff (h i s)

theorem duplicate {r : Int} {X : ι → Region} {a a' : ι → V}
    (h : Agree r X a a') (i : ι) (s : Small r (X i))
    (f : V → V → V) : f (a i) (a i) = f (a' i) (a' i) :=
  by rw [h i s]

/-- A correction for an excluded log cluster is used only once, no
matter how many selected flagged entries it meets. -/
def touched (m : ι → κ → Bool) (ks : List κ) (i : ι) : Bool :=
  ks.any (m i)

def kept (m : ι → κ → Bool) (ks : List κ) (i : ι) : Bool :=
  !(touched m ks i)

def score (w : ι → Int) : List ι → Int
  | [] => 0
  | i :: is => w i + score w is

theorem dual_sum (w : ι → Int) (p : ι → Bool) (xs : List ι) :
    score w (xs.filter (fun i => !(p i))) =
    score w xs - score w (xs.filter p) := by
  induction xs with
  | nil => simp [score]
  | cons a xs ih =>
    cases h : p a <;> simp [List.filter_cons,h,score] at * <;> omega

theorem exclusion (w : ι → Int) (m : ι → κ → Bool) (ks : List κ) (xs : List ι) :
    score w (xs.filter (kept m ks)) =
    score w xs - score w (xs.filter (touched m ks)) :=
  dual_sum w (touched m ks) xs

theorem touch_iff (m : ι → κ → Bool) (ks : List κ) (i : ι) :
    touched m ks i = true ↔ ∃ k ∈ ks, m i k = true := by
  simp [touched]

theorem extend_disjoint (m : ι → κ → Bool) (ks more : List κ) (i : ι)
    (h : ∀ k ∈ more, m i k = false) :
    touched m (ks ++ more) i = touched m ks i := by
  have d : more.any (m i) = false := by
    simp only [List.any_eq_false]
    intro x hx
    rw [h x hx]
    decide
  simp [touched,List.any_append,d]

theorem two_touch (i : ι) (u v : κ) (w : ι → Int) (m : ι → κ → Bool)
    (a : m i u = true) (b : m i v = true) :
    score w ([i].filter (touched m [u,v])) = w i ∧
    score w ([i].filter (touched m [u])) +
      score w ([i].filter (touched m [v])) = 2*w i := by
  simp [score,touched,a,b]
  omega

end InheritedSplice
