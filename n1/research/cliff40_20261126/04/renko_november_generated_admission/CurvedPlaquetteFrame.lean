import Lean

/-! Finite algebra of the curved two-plaquette chart. The scalar product is
bilinear (there is no conjugation). Analytic branch selection and the physical
integral estimates are proved in the accompanying note. -/

namespace CurvedPlaquetteFrame

structure Vec3 (K : Type) where
  x : K
  y : K
  z : K

section Gram
variable {K : Type} [Lean.Grind.CommRing K]

def dot (a b : Vec3 K) : K := a.x*b.x + a.y*b.y + a.z*b.z

def cross (a b : Vec3 K) : Vec3 K :=
  ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩

def scale (t : K) (a : Vec3 K) : Vec3 K := ⟨t*a.x, t*a.y, t*a.z⟩

def sub (a b : Vec3 K) : Vec3 K := ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩

def gramDet (p q : Vec3 K) : K := dot p p * dot q q - dot p q ^ 2

def residual (p q : Vec3 K) : Vec3 K :=
  sub (scale (dot p p) q) (scale (dot p q) p)

theorem cross_sq (p q : Vec3 K) :
    dot (cross p q) (cross p q) = gramDet p q := by
  dsimp [dot, cross, gramDet, dot]
  grind only

theorem cross_perpendicular (p q : Vec3 K) :
    dot p (cross p q) = 0 ∧ dot q (cross p q) = 0 := by
  dsimp [cross, dot]
  constructor <;> grind only

theorem residual_gram (p q : Vec3 K) :
    dot p (residual p q) = 0 ∧
    dot (residual p q) (residual p q) = dot p p * gramDet p q := by
  dsimp [residual, scale, sub, gramDet, dot]
  constructor <;> grind only

theorem scale_dot (a b : Vec3 K) (t s : K) :
    dot (scale t a) (scale s b) = t*s*dot a b := by
  dsimp [scale, dot]
  grind only

/-- For the chosen inverse square roots, the first two columns are
orthonormal. The third column is their cross product, hence the oriented
volume, namely the scalar product of that cross product with column three,
is one. -/
theorem normalized_oriented_frame (p q : Vec3 K) (t s : K)
    (ht : t*t*dot p p = 1) (hs : s*s*gramDet p q = 1) :
    let e := scale t p
    let f := scale (t*s) (residual p q)
    let n := cross e f
    dot e e = 1 ∧ dot f f = 1 ∧ dot e f = 0 ∧
    dot e n = 0 ∧ dot f n = 0 ∧ dot n n = 1 := by
  dsimp only
  have he := (scale_dot p p t t).trans ht
  have hf : dot (scale (t*s) (residual p q)) (scale (t*s) (residual p q)) = 1 := by
    rw [scale_dot, (residual_gram p q).2]
    calc
      _ = (t*t*dot p p) * (s*s*gramDet p q) := by grind only
      _ = 1 := by rw [ht, hs]; grind only
  have hef : dot (scale t p) (scale (t*s) (residual p q)) = 0 := by
    rw [scale_dot, (residual_gram p q).1]
    grind only
  have hperp := cross_perpendicular (scale t p) (scale (t*s) (residual p q))
  refine ⟨he, hf, hef, hperp.1, hperp.2, ?_⟩
  rw [cross_sq, gramDet, he, hf, hef]
  grind only
/-- The oriented normal obtained from the first two columns is also the
original cross product divided by the chosen Gram determinant root. -/
theorem normalized_normal (p q : Vec3 K) (t s : K) (ht : t*t*dot p p = 1) :
    cross (scale t p) (scale (t*s) (residual p q)) = scale s (cross p q) := by
  calc
    _ = scale ((t*t*dot p p)*s) (cross p q) := by
      cases p
      cases q
      dsimp [scale, cross, residual, sub, dot]
      congr 1 <;> grind only
    _ = _ := by rw [ht, Lean.Grind.Semiring.one_mul]
end Gram

/-- The exact slack in the trial-field energy estimate. Here r = p / L^4. -/
theorem trial_energy_slack {K : Type} [Lean.Grind.CommRing K] (r C D δ w : K) :
    (96 + 4*r*C^2)*δ^2 + (6 + 4*r*D^2)*w^2
      - (3*(w+4*δ)^2 + 2*r*(C*δ+D*w)^2)
    = 3*(w-4*δ)^2 + 2*r*(C*δ-D*w)^2 := by grind only

open Std Lean.Grind in
theorem trial_energy_bound {K : Type} [CommRing K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
    (r C D δ w energy : K) (hr : 0 ≤ r)
    (h : energy ≤ 3*(w+4*δ)^2 + 2*r*(C*δ+D*w)^2) :
    energy ≤ (96 + 4*r*C^2)*δ^2 + (6 + 4*r*D^2)*w^2 := by
  have h1 := OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg (R := K) 3)
    (OrderedRing.sq_nonneg (a := w-4*δ))
  have h2 := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg (R := K) 2) hr)
    (OrderedRing.sq_nonneg (a := C*δ-D*w))
  have slack := trial_energy_slack r C D δ w
  grind only

/-- With b² = ‖c‖ and a = ‖q‖ this clears the denominator m in
the two-term Cauchy estimate at the actual Schur solution. -/
theorem massive_schur_slack {K : Type} [Lean.Grind.CommRing K]
    (m b a x r : K) :
    (m*b^2+a^2)*(m*x^2+r^2) - m*(a*x+b*r)^2 = (m*b*x-a*r)^2 := by grind only

section MassiveHistory
open Std Lean.Grind
variable {K : Type} [CommRing K] [LE K] [LT K]
  [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem massive_schur_equality (m b a x r : K) :
    (m*b^2+a^2)*(m*x^2+r^2) = m*(a*x+b*r)^2 ↔ m*b*x = a*r := by
  have h := massive_schur_slack m b a x r
  constructor
  · intro he
    apply Classical.byContradiction
    intro hne
    have hd : m*b*x-a*r ≠ 0 := by intro hz; apply hne; grind only
    have hp := OrderedRing.sq_pos (a := m*b*x-a*r) hd
    grind only
  · intro he
    rw [he] at h
    grind only

/-- z = ‖y‖, x is the norm of the solved microscopic vector and
r = ‖c^(-1/2)(y−qx)‖. The actual vector identities enter as the two scalar
input bounds. No symmetry or variational minimum for D is assumed here. -/
theorem massive_schur_lower (m b a x r z energy : K) (hm : 0 ≤ m)
    (hy : z^2 ≤ (a*x+b*r)^2) (he : m*x^2+r^2 ≤ energy) :
    m*z^2 ≤ (m*b^2+a^2)*energy := by
  have hb := OrderedRing.mul_nonneg hm (OrderedRing.sq_nonneg (a := b))
  have ha := OrderedRing.sq_nonneg (a := a)
  have hcoef : 0 ≤ m*b^2+a^2 := by grind only
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hy hm
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left he hcoef
  have hs := massive_schur_slack m b a x r
  have hp := OrderedRing.sq_nonneg (a := m*b*x-a*r)
  grind only

/-- For the elementary contact I/3 + A c Aᵀ, ‖A‖² ≤ 1/3 gives the
scalar norm recurrence below. The conclusion is 2 L ‖c_n‖ ≤ L−1 for L=3^n,
without requiring that the color matrices be isotropic. -/
theorem massive_contact_history (c : Nat → K) (hc : c 0 = 0)
    (step : ∀ j, 3*c (j+1) ≤ 1+c j) (n : Nat) :
    2*(3:K)^n*c n ≤ (3:K)^n-1 := by
  have h (j : Nat) : 0 ≤ (3:K)^j ∧ 2*(3:K)^j*c j ≤ (3:K)^j-1 := by
    induction j with
    | zero =>
      rw [Semiring.pow_zero, hc]
      constructor <;> grind only
    | succ k ih =>
      rw [Semiring.pow_succ]
      have hp := OrderedRing.mul_nonneg ih.1 (OrderedRing.ofNat_nonneg (R := K) 3)
      have hs := OrderedRing.mul_le_mul_of_nonneg_left (step k) ih.1
      exact ⟨hp, by grind only⟩
  exact (h n).2
end MassiveHistory

/-- A frame acting on one representation space, with its two-sided inverse.
Linear frames and gauge transformations supply these maps by evaluation. -/
structure Frame (A : Type) where
  apply : A → A
  undo : A → A
  leftInverse : ∀ a, undo (apply a) = a
  rightInverse : ∀ a, apply (undo a) = a

def Frame.comp {A : Type} (g r : Frame A) : Frame A where
  apply a := g.apply (r.apply a)
  undo a := r.undo (g.undo a)
  leftInverse a := by rw [g.leftInverse, r.leftInverse]
  rightInverse a := by rw [r.rightInverse, g.rightInverse]

section FrameNaturality
variable {K : Type} [Lean.Grind.CommRing K]

private theorem dot_separates (p q : Vec3 K) (h : ∀ a, dot a p = dot a q) : p = q := by
  cases p
  cases q
  have hx := h ⟨1,0,0⟩
  have hy := h ⟨0,1,0⟩
  have hz := h ⟨0,0,1⟩
  dsimp [dot] at hx hy hz
  congr 1 <;> grind only

/-- A bijective isometry preserving the oriented volume intertwines cross
products. This covers real rotations and their complex orthogonal extensions. -/
theorem proper_rotation_cross (r : Frame (Vec3 K))
    (isometry : ∀ a b, dot (r.apply a) (r.apply b) = dot a b)
    (oriented : ∀ a b c, dot (r.apply a) (cross (r.apply b) (r.apply c))
      = dot a (cross b c)) (p q : Vec3 K) :
    r.apply (cross p q) = cross (r.apply p) (r.apply q) := by
  apply dot_separates
  intro a
  calc
    _ = dot (r.apply (r.undo a)) (r.apply (cross p q)) := by rw [r.rightInverse]
    _ = dot (r.undo a) (cross p q) := isometry _ _
    _ = dot (r.apply (r.undo a)) (cross (r.apply p) (r.apply q)) := (oriented _ _ _).symm
    _ = _ := by rw [r.rightInverse]

/-- The whole oriented frame commutes with a proper linear isometry when the
same scalar branches are used. -/
theorem columns_equivariant (r : Frame (Vec3 K))
    (linearScale : ∀ k a, r.apply (scale k a) = scale k (r.apply a))
    (linearSub : ∀ a b, r.apply (sub a b) = sub (r.apply a) (r.apply b))
    (isometry : ∀ a b, dot (r.apply a) (r.apply b) = dot a b)
    (oriented : ∀ a b c, dot (r.apply a) (cross (r.apply b) (r.apply c))
      = dot a (cross b c)) (p q : Vec3 K) (t s : K) :
    let e := scale t p
    let f := scale (t*s) (residual p q)
    let e' := scale t (r.apply p)
    let f' := scale (t*s) (residual (r.apply p) (r.apply q))
    r.apply e = e' ∧ r.apply f = f' ∧ r.apply (cross e f) = cross e' f' := by
  dsimp only
  have he := linearScale t p
  have hf : r.apply (scale (t*s) (residual p q)) =
      scale (t*s) (residual (r.apply p) (r.apply q)) := by
    simp only [linearScale, residual, linearSub, isometry]
  exact ⟨he, hf, by rw [proper_rotation_cross r isometry oriented, he, hf]⟩
end FrameNaturality

/-- The inner link, in its two endpoint frames. -/
def inner {A B : Type} (x : Frame A) (u : B → A) (y : Frame B) : B → A :=
  fun b => x.undo (u (y.apply b))

/-- Reattach the endpoint frames. The tensor block itself may be singular. -/
def outer {A B : Type} (x : Frame A) (u : B → A) (y : Frame B) : B → A :=
  fun b => x.apply (u (y.undo b))

theorem inner_gauge_invariant {A B : Type} (x gx : Frame A) (y gy : Frame B)
    (u : B → A) :
    inner (gx.comp x) (outer gx u gy) (gy.comp y) = inner x u y := by
  funext b
  simp only [Frame.comp, inner, outer, Frame.leftInverse]

theorem tensor_endpoint_covariance {A B : Type} (x gx : Frame A) (y gy : Frame B)
    (block : B → A) :
    outer (gx.comp x) block (gy.comp y) = outer gx (outer x block y) gy := rfl

/-- Two lifts in the reference sheet agree on every edge if the normalized
adjoint links agree. A single representative can be the field reconstructed
from one simultaneous choice of site lifts. No such choice enters the result. -/
theorem lifted_target_overlap {E L D : Type} (adj : L → D) (deck : L → L)
    (sameFiber : ∀ a b, adj a = adj b → a = b ∨ a = deck b)
    (sheet : E → L → Prop)
    (separated : ∀ e b, sheet e b → ¬sheet e (deck b))
    (w w' : E → L) (hw : ∀ e, sheet e (w e)) (hw' : ∀ e, sheet e (w' e))
    (overlap : ∀ e, adj (w e) = adj (w' e)) : w = w' := by
  funext e
  rcases sameFiber _ _ (overlap e) with h | h
  · exact h
  · exact False.elim (separated e _ (hw' e) (h ▸ hw e))

/-- `Reads` is restricted to the common input domain, so the local statement
does not assume that an arbitrary partial reset remains in the chart. -/
def Reads {E X T : Type} (domain : (E → X) → Prop)
    (sites : E → Prop) (f : (E → X) → T) : Prop :=
  ∀ u v, domain u → domain v → (∀ e, sites e → u e = v e) → f u = f v

/-- Complete determining support of a pulled-back atom: each of its two
exposed frames and every inner-link read contribute their actual input reads. -/
theorem moving_atom_reads {E F X Y A B : Type}
    (domain : (E → X) → Prop) (chart : (F → Y) → Prop)
    (w : (E → X) → F → Y) (atom : (F → Y) → B → A)
    (rx : (E → X) → Frame A) (ry : (E → X) → Frame B)
    (a : F → Prop) (left right : E → Prop) (reads : F → E → Prop)
    (mapsTo : ∀ u, domain u → chart (w u))
    (hAtom : Reads chart a atom) (hx : Reads domain left rx) (hy : Reads domain right ry)
    (hw : ∀ f, a f → Reads domain (reads f) (fun u => w u f)) :
    Reads domain (fun e => left e ∨ right e ∨ ∃ f, a f ∧ reads f e)
      (fun u => outer (rx u) (atom (w u)) (ry u)) := by
  intro u v hu hv agree
  have ex := hx u v hu hv (fun e h => agree e (Or.inl h))
  have ey := hy u v hu hv (fun e h => agree e (Or.inr (Or.inl h)))
  have ea := hAtom (w u) (w v) (mapsTo u hu) (mapsTo v hv) (fun f hf =>
    hw f hf u v hu hv (fun e he => agree e (Or.inr (Or.inr ⟨f,hf,he⟩))))
  change outer (rx u) (atom (w u)) (ry u) = outer (rx v) (atom (w v)) (ry v)
  rw [ex, ey, ea]

#print axioms cross_sq
#print axioms cross_perpendicular
#print axioms residual_gram
#print axioms scale_dot
#print axioms normalized_oriented_frame
#print axioms normalized_normal
#print axioms trial_energy_slack
#print axioms trial_energy_bound
#print axioms massive_schur_slack
#print axioms massive_schur_equality
#print axioms massive_schur_lower
#print axioms massive_contact_history
#print axioms dot_separates
#print axioms proper_rotation_cross
#print axioms columns_equivariant
#print axioms inner_gauge_invariant
#print axioms tensor_endpoint_covariance
#print axioms lifted_target_overlap
#print axioms moving_atom_reads

end CurvedPlaquetteFrame
