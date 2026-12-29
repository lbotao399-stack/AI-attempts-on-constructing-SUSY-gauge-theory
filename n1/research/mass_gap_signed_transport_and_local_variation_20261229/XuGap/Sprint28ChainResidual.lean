import XuGap.Sprint28FrameBlocks

/-!
Column transport uses pullback of test rows. A change of frame is
subtracted at both ends of every link. The defect of an actual curve
is computed from its tangent, without a hypothesis that it vanishes.
-/
namespace XuGap.Sprint28

variable {K V U E S T J : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Pullback b from output to input tests, with actual tangent db.
For a covariant moving column db = b R - G b. -/
def residual (G : V → V) (R : S → S) (b db : S → V) (x : S) : V :=
  db x + G (b x) - b (R x)

/-- The intermediate frame drops out of the product rule. Every defect
remains, transported from its own level. This can be iterated with
different slot spaces at successive steps. -/
theorem residual_comp [AddCommGroup U] [Module K U]
    (G : V → V) (M : U → U) (R : S → S)
    (b : U →ₗ[K] V) (db : U → V) (c dc : S → U) (x : S) :
    residual G R (b ∘ c) (fun y => db (c y) + b (dc y)) x =
      residual G M b db (c x) + b (residual M R c dc x) := by
  simp only [residual, Function.comp_apply, map_sub, map_add]
  abel

/-- Average over transports with the actual common endpoints. Fixed
weights may include signs and waves. A varying weight has its own term. -/
theorem residual_average (G : V →ₗ[K] V) (R : S → S) (s : Finset J) (w : J → K)
    (b db : J → S → V) (x : S) :
    residual G R (fun y => ∑ i ∈ s, w i • b i y) (fun y => ∑ i ∈ s, w i • db i y) x =
      ∑ i ∈ s, w i • residual G R (b i) (db i) x := by
  simp only [residual, map_sum, map_smul, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

/-- The row action of the physical frame is linear, as required for
averaging over individual transported paths. -/
def rowMap (s : Finset J) (φ : J → V →ₗ[K] K) (k : J → V) : V →ₗ[K] V where
  toFun := drift s φ k
  map_add' := by
    intro u v
    simp only [drift, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    classical
    simp only [drift, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => simp only [Finset.sum_insert hj, smul_add, ih]

variable [AddCommGroup E] [Module K E]

/-- Final retained reading in original order. Given arbitrary derivatives
dv, db, remove precisely the coordinated frame part. Keep the measured
rotation, the root action, the column defect and the remaining ket. -/
theorem retained_residual
    (X : V →ₗ[K] (E →ₗ[K] E)) (β : E →ₗ[K] K) (s : Finset J)
    (D : J → E →ₗ[K] E) (φ : J → V →ₗ[K] K) (e : J → V)
    (plus : J → Bool) (A : J → J → K)
    (car : ∀ i ∈ s, Mixed X (D i) (φ i))
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → φ i (e j) = 0)
    (diag : ∀ i ∈ s, A i i = 0) (skew : ∀ i ∈ s, ∀ j ∈ s, A j i = -A i j)
    (anti : ∀ x y v, X x (X y v) = -X y (X x v))
    (vac : ∀ i ∈ s, ∀ w, β (D i w) = 0)
    (a : T → V) (I : List T) (b db : S → V) (R : S → S) (o : List S) (v dv : E) :
    let G := rowMap s φ (frameRows s e A)
    β (word X a I (word X b o dv)) + β (word X a I (vary X b db o v)) =
      β (vary X a (G ∘ a) I (word X b o v)) +
      β (word X a I (vary X b (b ∘ R) o v)) +
      β (word X a I (vary X b (residual G R b db) o v)) +
      β (word X a I (word X b o (dv - physicalFrame X s D e plus A v))) := by
  let G := rowMap s φ (frameRows s e A)
  have h := physical_retained X s D φ e plus A car off diag skew anti β vac a I b
    (fun x => b (R x) + residual G R b db x) o v (dv - physicalFrame X s D e plus A v)
  have hp : (fun x => b (R x) + residual G R b db x - drift s φ (frameRows s e A) (b x)) = db := by
    funext x
    change b (R x) + (db x + G (b x) - b (R x)) - G (b x) = db x
    abel
  dsimp only at h
  rw [add_sub_cancel, hp, vary_add X b (fun x => b (R x)) (residual G R b db)] at h
  simpa only [map_add, add_assoc] using h

end XuGap.Sprint28

#print axioms XuGap.Sprint28.residual
#print axioms XuGap.Sprint28.residual_comp
#print axioms XuGap.Sprint28.residual_average
#print axioms XuGap.Sprint28.rowMap
#print axioms XuGap.Sprint28.retained_residual
