import OsTrack

/-!
# Uniqueness of noncommutative developments by local constancy of their ratio
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [Group K]
variable {f : G → K}

theorem same_increment {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {a b : X → K} {d : X → X → K}
    (ha : ∀ t, ∀ᶠ u in 𝓝 t, a u = a t * d t u)
    (hb : ∀ t, ∀ᶠ u in 𝓝 t, b u = b t * d t u) (t s : X) :
    a t * (b t)⁻¹ = a s * (b s)⁻¹ := by
  have lc : IsLocallyConstant (fun x => a x * (b x)⁻¹) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 ?_
    intro x
    filter_upwards [ha x, hb x] with y hy ky
    rw [hy, ky, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact lc.apply_eq_of_preconnectedSpace t s

theorem developments_eq {p : I → G} {a b : I → K}
    (ha : Develops f p a) (hb : Develops f p b) : a = b := by
  funext t
  have h := same_increment (d := fun s u => f ((p s)⁻¹ * p u)) ha.2 hb.2 t 0
  rw [ha.1,hb.1,inv_one,one_mul] at h
  exact mul_inv_eq_one.mp h

#print axioms OsReflection.same_increment
#print axioms OsReflection.developments_eq
end OsReflection
