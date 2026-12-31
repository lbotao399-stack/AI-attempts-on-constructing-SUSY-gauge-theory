import Std

/-! Centered Wilson disk estimates on the real part of an inner product.
Lean 4.36.0, core/Std. No finite-dimensional or normality assumption. -/

namespace D10
open Std Lean.Grind

variable {R : Type} [CommRing R] [LE R]

/-- The real Gram pairing and real linear combinations. A complex inner
product space realizes these operations by `Re ⟨·,·⟩` and `a x + b y`. -/
structure GramSpace (R E : Type) [CommRing R] [LE R] where
  pair : E → E → R
  comb : R → E → R → E → E
  symm : ∀ x y, pair x y = pair y x
  linear : ∀ z a x b y, pair z (comb a x b y) = a * pair z x + b * pair z y
  nonneg : ∀ x, 0 ≤ pair x x

variable {E : Type} (G : GramSpace R E)

/-- Expansion of the quadratic form of a two-vector combination. -/
theorem gram_expand (a b : R) (v h : E) :
    G.pair (G.comb a v b h) (G.comb a v b h) =
      a^2 * G.pair v v + 2*a*b*G.pair v h + b^2 * G.pair h h := by
  rw [G.linear, G.symm (G.comb a v b h) v, G.symm (G.comb a v b h) h,
    G.linear, G.linear, G.symm h v]
  grind only

/-- Positive decomposition of the quadratic-form gap for D = (m + 4)I - H.
Here h is H v. In particular h is free to depend on every component of v. -/
theorem disk_gap (m : R) (v h : E) :
    let d := G.comb (m+4) v (-1) h
    let p := G.comb 4 v 1 h
    8 * ((m+8) * G.pair v d - G.pair d d) =
      m * G.pair p p + (m+8) * (16*G.pair v v - G.pair h h) := by
  dsimp only
  rw [G.linear, gram_expand, gram_expand]
  grind only

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Wilson hopping norm bound gives the disk estimate at each vector. -/
theorem disk_bound (m : R) (hm : 0 ≤ m) (v h : E)
    (hh : G.pair h h ≤ 16 * G.pair v v) :
    let d := G.comb (m+4) v (-1) h
    G.pair d d ≤ (m+8) * G.pair v d := by
  dsimp only
  have hgap := disk_gap G m v h
  dsimp only at hgap
  have h1 := OrderedRing.mul_nonneg hm (G.nonneg (G.comb 4 v 1 h))
  have h2 := OrderedRing.mul_nonneg (show (0:R) ≤ m+8 by grind)
    (OrderedAdd.sub_nonneg_iff.mpr hh)
  grind only

/-- Substitution of an actual right inverse turns the disk bound into
accretivity of the inverse, without a norm bound on the inverse. -/
theorem inverse_price (m : R) (hm : 0 ≤ m) (H S : E → E)
    (hop : ∀ v, G.pair (H v) (H v) ≤ 16 * G.pair v v)
    (rightInv : ∀ w, G.comb (m+4) (S w) (-1) (H (S w)) = w) (w : E) :
    G.pair w w ≤ (m+8) * G.pair w (S w) := by
  have h := disk_bound G m hm (S w) (H (S w)) (hop (S w))
  dsimp only at h
  rw [rightInv, G.symm (S w) w] at h
  exact h

/-- The bound survives compression to source vectors when the embedding is
isometric and the return map is its real adjoint. -/
theorem compressed_inverse_price {F : Type} (T : GramSpace R F)
    (m : R) (hm : 0 ≤ m) (H S : E → E) (J : F → E) (K : E → F)
    (hop : ∀ v, G.pair (H v) (H v) ≤ 16 * G.pair v v)
    (rightInv : ∀ w, G.comb (m+4) (S w) (-1) (H (S w)) = w)
    (isometry : ∀ z, G.pair (J z) (J z) = T.pair z z)
    (adjoint : ∀ z u, G.pair (J z) u = T.pair z (K u)) (z : F) :
    T.pair z z ≤ (m+8) * T.pair z (K (S (J z))) := by
  have bound := inverse_price G m hm H S hop rightInv (J z)
  rwa [isometry, adjoint] at bound

/-- In the one-dimensional pairing xy, v = 1 and H v = -4 give Dv = m+8.
Consequently a strictly smaller disk constant fails on this admissible vector. -/
theorem endpoint_sharp (m k : R) (hm : 0 ≤ m) (hk : k < m+8) :
    k * ((m+4) * 1 - (-4)) < ((m+4) * 1 - (-4))^2 := by
  have hp : 0 < m+8 := by grind
  have hw := OrderedRing.mul_lt_mul_of_pos_right hk hp
  grind only

#print axioms gram_expand
#print axioms disk_gap
#print axioms disk_bound
#print axioms inverse_price
#print axioms compressed_inverse_price
#print axioms endpoint_sharp
end D10
