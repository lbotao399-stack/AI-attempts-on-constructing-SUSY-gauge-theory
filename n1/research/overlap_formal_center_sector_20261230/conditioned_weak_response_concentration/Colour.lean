import Std

namespace ColourCoincidence

/-- Entries of the real symmetric Weyl colour density in a real frame. -/
structure Tensor where
  x : Int
  y : Int
  z : Int
  xy : Int
  yz : Int
  zx : Int

def trace (p : Tensor) := p.x + p.y + p.z

def pairing (p q : Tensor) :=
  p.x*q.x + p.y*q.y + p.z*q.z + 2*(p.xy*q.xy + p.yz*q.yz + p.zx*q.zx)

/-- Trace pairing with the conjugate by the generator in the i,j plane. -/
def turn (pi pj pij qi qj qij : Int) := pi*qj + pj*qi - 2*(pij*qij)

def axes (p q : Tensor) :=
  turn p.x p.y p.xy q.x q.y q.xy +
  turn p.y p.z p.yz q.y q.z q.yz +
  turn p.z p.x p.zx q.z q.x q.zx

theorem contraction (p q : Tensor) :
    axes p q + pairing p q = trace p * trace q := by
  simp only [axes, turn, pairing, trace, Int.add_mul, Int.mul_add]
  omega

/-- Given a budget on the measured current and the squared residual,
subtract exactly the error that can be covered by that budget. -/
def safe (pq mismatch cost : Nat) : Nat := pq*mismatch - cost

theorem subtractCost (a pq mismatch cost measured : Nat)
    (h : a*(pq*mismatch) ≤ measured + a*cost) :
    a * safe pq mismatch cost ≤ measured := by
  rw [safe, Nat.mul_sub]
  omega

/-- A site can contribute a fraction of its entire weak derivative.
The activation price a already includes the squared link weight,
the majority trace and the corrected mismatch. -/
def selected (d n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a,q)::xs => min d (n*a)*q + selected d n xs

def charge : List (Nat × Nat) → Nat
  | [] => 0
  | (a,q)::xs => a*q + charge xs

theorem activate (d n : Nat) (xs : List (Nat × Nat)) :
    selected d n xs ≤ n*charge xs := by
  induction xs with
  | nil => simp [selected,charge]
  | cons x xs ih =>
    rcases x with ⟨a,q⟩
    rw [selected,charge,Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) ih

theorem selectedAll (d n : Nat) (xs : List (Nat × Nat))
    (detect : ∀ t ∈ xs, d ≤ n*t.1) :
    selected d n xs = d*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [selected]
  | cons x xs ih =>
    have hx := detect x (by simp)
    have he := ih (fun t ht => detect t (List.mem_cons_of_mem _ ht))
    rcases x with ⟨a,q⟩
    rw [selected, Nat.min_eq_left hx, he, List.map_cons, List.sum_cons, Nat.mul_add]

end ColourCoincidence
