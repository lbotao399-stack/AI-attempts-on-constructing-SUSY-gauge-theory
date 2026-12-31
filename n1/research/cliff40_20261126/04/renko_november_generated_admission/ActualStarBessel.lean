import Std

/-!
# Finite weighted Bessel inequality for orthogonal star scores

Lean 4.19.0, Std. The sample weights are arbitrary nonnegative integers.
Scores, observables and cleared projection coefficients have signed integer
coordinates. A finite rational calculation is recovered by clearing common
denominators in coordinates and masses and then scaling the observable
so the orthogonal projection coefficients are integers. The physical
orthogonality and conditional Haar integrals appear in the written proof.
-/

namespace ActualStarBessel

variable {ι : Type}

def dot (w : ι → Nat) (f g : ι → Int) : List ι → Int
  | [] => 0
  | i :: xs => (w i : Int) * f i * g i + dot w f g xs

def subtract (f g : ι → Int) (c : Int) (i : ι) : Int :=
  f i - c*g i

structure Term (ι : Type) where
  coeff : Int
  score : ι → Int

private theorem twice (x : Int) : 2*x = x+x := by omega

private theorem twiceRight (x : Int) : x*2 = x+x := by omega

local macro "polynomial" : tactic =>
  `(tactic| (simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      twice, twiceRight, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at * <;> omega))

theorem dotSubtract (w : ι → Nat) (f g h : ι → Int) (c : Int) (xs : List ι) :
    dot w (subtract f g c) h xs = dot w f h xs - c*dot w g h xs := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    simp only [dot, subtract, ih]
    polynomial

theorem squaredResidual (w : ι → Nat) (f g : ι → Int) (c : Int) (xs : List ι) :
    dot w (subtract f g c) (subtract f g c) xs =
      dot w f f xs - 2*c*dot w f g xs + c*c*dot w g g xs := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    simp only [dot, subtract, ih]
    polynomial

theorem nonnegativeEnergy (w : ι → Nat) (f : ι → Int) (xs : List ι) :
    0 ≤ dot w f f xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    have hs : 0 ≤ f i * f i := by
      rcases Int.le_total 0 (f i) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have hw : 0 ≤ (w i : Int) := by omega
    simp only [dot, Int.mul_assoc]
    exact Int.add_nonneg (Int.mul_nonneg hw hs) ih

def residual (f : ι → Int) : List (Term ι) → ι → Int
  | [] => f
  | t :: ts => subtract (residual f ts) t.score t.coeff

def projectionEnergy (w : ι → Nat) (xs : List ι) : List (Term ι) → Int
  | [] => 0
  | t :: ts => t.coeff*t.coeff * dot w t.score t.score xs + projectionEnergy w xs ts

/-- Pairwise orthogonality, in the orientation of the residual expansion. -/
def orthogonal (w : ι → Nat) (xs : List ι) : List (Term ι) → Prop
  | [] => True
  | t :: ts => (∀ u ∈ ts, dot w u.score t.score xs = 0) ∧ orthogonal w xs ts

theorem orthogonalResidual (w : ι → Nat) (xs : List ι) (f h : ι → Int)
    (ts : List (Term ι)) (hz : ∀ u ∈ ts, dot w u.score h xs = 0) :
    dot w (residual f ts) h xs = dot w f h xs := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hh := hz t (by simp)
    have ht := ih (fun u hu => hz u (List.mem_cons_of_mem _ hu))
    simp [residual, dotSubtract, hh, ht]

/-- With the projection equation imposed separately for each score,
the entire residual energy and all resolved energies sum to the original
energy. The squared norm of each score may have a distinct value. -/
theorem pythagoras (w : ι → Nat) (xs : List ι) (f : ι → Int) (ts : List (Term ι))
    (ho : orthogonal w xs ts)
    (hp : ∀ u ∈ ts, dot w f u.score xs = u.coeff * dot w u.score u.score xs) :
    dot w (residual f ts) (residual f ts) xs + projectionEnergy w xs ts =
      dot w f f xs := by
  induction ts with
  | nil => simp [residual, projectionEnergy]
  | cons t ts ih =>
    have h0 := orthogonalResidual w xs f t.score ts ho.1
    have h1 := hp t (by simp)
    have h2 := ih ho.2 (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    simp only [residual, projectionEnergy, squaredResidual, h0, h1]
    polynomial

/-- Per-score normalization is included through the projection equations.
For a scaled observable D*f one can use coefficients
D*<f,s_j>/<s_j,s_j>; null scores can be removed. -/
theorem bessel (w : ι → Nat) (xs : List ι) (f : ι → Int) (ts : List (Term ι))
    (ho : orthogonal w xs ts)
    (hp : ∀ u ∈ ts, dot w f u.score xs = u.coeff * dot w u.score u.score xs) :
    projectionEnergy w xs ts ≤ dot w f f xs := by
  have he := pythagoras w xs f ts ho hp
  have hn := nonnegativeEnergy w (residual f ts) xs
  omega

#print axioms dotSubtract
#print axioms squaredResidual
#print axioms nonnegativeEnergy
#print axioms orthogonalResidual
#print axioms pythagoras
#print axioms bessel

end ActualStarBessel
