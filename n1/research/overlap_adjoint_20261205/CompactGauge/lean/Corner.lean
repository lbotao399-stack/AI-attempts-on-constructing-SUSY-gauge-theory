import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic

/-! Transport on a graph with a group variable per oriented edge.
A vertex rotation is applied to every occurrence, including inverses. -/
namespace CompactGauge

variable {V E : Type*}

inductive Walk (s t : E → V) : V → V → Type _
  | stop (v) : Walk s t v v
  | forward {v} (e) : Walk s t v (s e) → Walk s t v (t e)
  | backward {v} (e) : Walk s t v (t e) → Walk s t v (s e)

variable {s t : E → V} {G : Type*} [Group G]

def read (u : E → G) {v w} : Walk s t v w → G
  | .stop _ => 1
  | .forward e p => u e * read u p
  | .backward e p => (u e)⁻¹ * read u p

def rotate (s t : E → V) (g : V → G) (u : E → G) (e : E) : G :=
  g (t e) * u e * (g (s e))⁻¹

theorem walk_rotation (g : V → G) (u : E → G)
    {v w : V} (p : Walk s t v w) :
    read (rotate s t g u) p = g w * read u p * (g v)⁻¹ := by
  induction p with
  | stop => simp [read]
  | forward e p ih => simp [read, ih, rotate, mul_assoc]
  | backward e p ih => simp [read, ih, rotate, mul_assoc]

/-- A single open end at x has zero average. The other walks can share
arbitrarily many edges and pass through x. No independence of words. -/
theorem open_end [DecidableEq V] {A I : Type*} [Zero A] [MulAction G A]
    (noFixed : ∀ z : A, (∀ h : G, h • z = z) → z = 0)
    (avg : ((E → G) → A) → A)
    (push : ∀ (h : G) (f : (E → G) → A),
      avg (fun u => h • f u) = h • avg f)
    (x v : V) (different : v ≠ x)
    (inv : ∀ (h : G) (f : (E → G) → A),
      avg (fun u => f (rotate s t (fun j => if j = x then h else 1) u)) = avg f)
    (p : Walk s t v x) (a b : I → V) (q : ∀ i, Walk s t (a i) (b i))
    (ha : ∀ i, a i ≠ x) (hb : ∀ i, b i ≠ x) (F : (I → G) → A) :
    avg (fun u => read u p • F (fun i => read u (q i))) = 0 := by
  apply noFixed
  intro h
  rw [← push]
  refine Eq.trans ?_ (inv h (fun u => read u p • F (fun i => read u (q i))))
  apply congrArg avg
  funext u
  have through :
      (fun i => read (rotate s t (fun j => if j = x then h else 1) u) (q i)) =
      (fun i => read u (q i)) := by
    funext i
    rw [walk_rotation]
    simp [ha i, hb i]
  rw [through, walk_rotation]
  simp [different, mul_smul]

end CompactGauge
