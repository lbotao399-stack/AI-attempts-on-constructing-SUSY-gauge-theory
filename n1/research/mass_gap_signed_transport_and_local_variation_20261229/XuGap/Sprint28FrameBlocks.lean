import XuGap.Sprint28MarkedOrder
import Mathlib.Algebra.Star.Basic

/-!
Normal ordering on the physical chiral blocks. The gauge generator is
spin blind and skew on the real color triplets. The X convention reverses
the order on plus only. The off-diagonal chiral blocks of a general link
derivative are outside this calculation.
-/
namespace XuGap.Sprint28

variable {K V E J S T : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
variable (X : V →ₗ[K] (E →ₗ[K] E))

/-- A general plus block need not have zero entries on its diagonal.
For a quaternionic pair the diagonal entries are conjugates, and for
an anti-Hermitian generator they are purely imaginary. The two scalar
contacts therefore cancel on every ket, leaving the negative transpose. -/
theorem paired_normal [Star K] (D D' : E →ₗ[K] E) (φ φ' : V →ₗ[K] K)
    (car : Mixed X D φ) (car' : Mixed X D' φ') (k k' : V)
    (paired : φ' k' = star (φ k)) (skew : star (φ k) = -φ k) (v : E) :
    X k (D v) + X k' (D' v) = -(D (X k v) + D' (X k' v)) := by
  rw [car k, car' k', paired, skew, neg_smul]
  abel

variable (s : Finset J) (D : J → E →ₗ[K] E) (φ : J → V →ₗ[K] K)
    (e : J → V) (plus : J → Bool) (A : J → J → K)

def frameRows (i : J) : V := ∑ j ∈ s, A i j • e j

/-- Physical a† A a grouped by the removal index on plus and the
creation index on minus. Use the J-spin rotated basis on plus. -/
def physicalFrame (v : E) : E :=
  ∑ i ∈ s, if plus i then
      ∑ j ∈ s, A j i • X (e j) (D i v)
    else
      ∑ j ∈ s, A i j • D i (X (e j) v)

variable (car : ∀ i ∈ s, Mixed X (D i) (φ i))
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ i (e j) = 0)
    (diag : ∀ i ∈ s, A i i = 0) (skew : ∀ i ∈ s, ∀ j ∈ s, A j i = -A i j)

include car off diag skew in
/-- The minus of normal ordering cancels the transpose of the skew
color matrix. This yields the *same* row action in both chiralities. -/
theorem physical_normal (v : E) :
    physicalFrame X s D e plus A v = generator X s D (frameRows s e A) v := by
  simp only [physicalFrame, generator, sum_at, LinearMap.comp_apply, frameRows,
    map_sum, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  split
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    by_cases h : i = j
    · subst j
      simp [diag i hi]
    rw [car i hi (e j), off i hi j hj h, zero_smul, zero_sub, skew i hi j hj,
      neg_smul, smul_neg, neg_neg]
  · rfl

include off diag in
/-- No diagonal self-hit survives even before summing over sites. -/
theorem frame_self (i : J) (hi : i ∈ s) : φ i (frameRows s e A i) = 0 := by
  simp only [frameRows, map_sum, map_smul]
  refine Finset.sum_eq_zero fun j hj => ?_
  by_cases h : i = j
  · subst j
    rw [diag i hi, zero_smul]
  rw [off i hi j hj h, smul_zero]

include car off diag skew in
/-- Signed first variation for the spin-blind physical frame action.
w and r include any non-frame part of the ket and retained column. -/
theorem physical_retained
    (anti : ∀ x y v, X x (X y v) = -X y (X x v))
    (β : E →ₗ[K] K) (vac : ∀ i ∈ s, ∀ w, β (D i w) = 0)
    (a : T → V) (I : List T) (b r : S → V) (o : List S) (v w : E) :
    let G := drift s φ (frameRows s e A)
    β (word X a I (word X b o (physicalFrame X s D e plus A v + w))) +
        β (word X a I (vary X b (fun x => r x - G (b x)) o v)) =
      β (vary X a (G ∘ a) I (word X b o v)) +
        β (word X a I (vary X b r o v)) +
        β (word X a I (word X b o w)) := by
  rw [physical_normal X s D φ e plus A car off diag skew]
  exact retained_variation X anti β s D φ (frameRows s e A) car vac a I b r o v w

end XuGap.Sprint28

#print axioms XuGap.Sprint28.paired_normal
#print axioms XuGap.Sprint28.frameRows
#print axioms XuGap.Sprint28.physicalFrame
#print axioms XuGap.Sprint28.physical_normal
#print axioms XuGap.Sprint28.frame_self
#print axioms XuGap.Sprint28.physical_retained
