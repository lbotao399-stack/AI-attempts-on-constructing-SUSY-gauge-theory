import XuGap.WardRecovery
import XuGap.WardTower

/-!
# One skew form for the equation, shifted rows and all birth contacts

The pairing is bilinear, without complex conjugation. In physical coordinates
it is u C⁻¹ vᵀ. The second operator is left contraction with C⁻¹ vᵀ.
The structure below needs no inverse of a kinetic matrix or of a state.
-/

noncomputable section
namespace XuGap.Measured

structure Frame (R X E : Type*) [CommRing R] [AddCommGroup X]
    [AddCommGroup E] [Module R E] where
  k : X → X → R
  skew : ∀ u v, k u v = -k v u
  add : ∀ u v w, k u (v + w) = k u v + k u w
  C : X → E →ₗ[R] E
  A : X → E →ₗ[R] E
  cc : ∀ u v x, C u (C v x) = -C v (C u x)
  aa : ∀ u v x, A u (A v x) = -A v (A u x)
  ac : ∀ u v x, A v (C u x) = k u v • x - C u (A v x)

end XuGap.Measured

namespace XuGap.Measured.Frame

variable {R X E I : Type*} [CommRing R] [AddCommGroup X]
    [AddCommGroup E] [Module R E] (P : Frame R X E)

theorem sub_right (u v w : X) : P.k u (v - w) = P.k u v - P.k u w := by
  rw [eq_sub_iff_add_eq, ← P.add, sub_add_cancel]

/-- Write h = gD. In left-deletion variables the second term is
minus the row g(1-D)C⁻¹ acting on the exterior derivative. -/
def equation (g h : X) : E →ₗ[R] E := P.C h + P.A (g - h)

variable (f r : I → X) (n : I → I → R)

/-- Elementary insertion in the ordered coefficient. -/
def entry (i : I) : E →ₗ[R] E := -P.C (r i) + P.A (f i + r i)

/-- Contact in the fused coefficient, retaining shared births. -/
def joint (i j : I) : R := P.k (r i) (f j) + n i j

/-- The physical equation measures each elementary incidence separately. -/
def hit (g h : X) (i : I) : R := P.k h (f i) + P.k g (r i)

/-- The sign from moving an odd equation through the measured insertion. -/
theorem entry_contact (g h : X) (i : I) (x : E) :
    P.equation g h (P.entry f r i x) =
      P.hit f r g h i • x - P.entry f r i (P.equation g h x) := by
  simp only [equation, entry, hit, LinearMap.add_apply, LinearMap.neg_apply,
    map_add, map_neg]
  rw [P.cc h (r i), P.aa (g-h) (f i + r i), P.ac (r i) (g-h),
    P.ac h (f i + r i), P.sub_right, P.add h, P.skew (r i) g, P.skew (r i) h]
  simp only [add_smul, sub_smul, neg_smul]
  abel

/-- The symmetric part of the two scalar terms pays precisely for the
anticommutator, even with no disjointness or rank assumptions on the rows. -/
theorem entry_compatible (hn : ∀ i j, n i j = -n j i) :
    Compatible (P.entry f r) (P.joint f r n) := by
  intro i j x
  simp only [joint, entry, LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg]
  rw [P.cc (r i) (r j), P.aa (f i + r i) (f j + r j),
    P.ac (r i) (f j + r j), P.ac (r j) (f i + r i),
    P.add (r i) (f j), P.add (r j) (f i), P.skew (r i) (r j), hn i j]
  simp only [add_smul, sub_smul, neg_smul]
  abel

/-- Negative of the left-source coefficient of the bare quadratic factor.
There is no equation-equation term. -/
def scalar (i j : I) : R :=
  P.k (f i) (r j) - P.k (f j) (r i) + P.k (r i) (r j) + n i j

theorem scalar_skew (hn : ∀ i j, n i j = -n j i) (i j : I) :
    P.scalar f r n i j = -P.scalar f r n j i := by
  simp only [scalar]
  rw [P.skew (r i) (r j), hn i j]
  abel

theorem paired_contact (i j : I) :
    P.scalar f r n i j - (-P.k (r j) (f i + r i)) = P.joint f r n i j := by
  rw [scalar, joint, P.add, P.skew (r j) (f i), P.skew (r j) (r i),
    P.skew (r i) (f j)]
  abel

theorem crossing (i j : I) (x : E) :
    P.A (f i + r i) ((-P.C (r j)) x) =
      (-P.k (r j) (f i + r i)) • x - (-P.C (r j)) (P.A (f i + r i) x) := by
  rw [LinearMap.neg_apply, map_neg, P.ac, neg_smul, LinearMap.neg_apply]
  abel

#print axioms XuGap.Measured.Frame
#print axioms XuGap.Measured.Frame.sub_right
#print axioms XuGap.Measured.Frame.equation
#print axioms XuGap.Measured.Frame.entry
#print axioms XuGap.Measured.Frame.joint
#print axioms XuGap.Measured.Frame.hit
#print axioms XuGap.Measured.Frame.entry_contact
#print axioms XuGap.Measured.Frame.entry_compatible
#print axioms XuGap.Measured.Frame.scalar
#print axioms XuGap.Measured.Frame.scalar_skew
#print axioms XuGap.Measured.Frame.paired_contact
#print axioms XuGap.Measured.Frame.crossing

end XuGap.Measured.Frame
