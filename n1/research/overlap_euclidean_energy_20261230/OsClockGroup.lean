import OsClockCalc
import OsClockComm

/-!
# The group law and commutation follow by continuity on dense sets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}
variable {B : ℝ → H →L[ℂ] H}

theorem extend_clock_commute (a : IsSelfAdjoint A) (d : DenseRange A)
    (h : ∀ t v, B t (A v) = cfc (clock t) A v)
    (C : H →L[ℂ] H) (b : Commute C A) (t : ℝ) (v : H) :
    C (B t v) = B t (C v) := by
  refine d.induction_on (p := fun x => C (B t x) = B t (C x)) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  have q : C (A u) = A (C u) := DFunLike.congr_fun b.eq u
  rw [h,q,h]
  exact DFunLike.congr_fun (commutes_clock a C b t).eq u

theorem extend_clock_add (a : IsSelfAdjoint A) (d : DenseRange A)
    (h : ∀ t v, B t (A v) = cfc (clock t) A v) (s t : ℝ) (v : H) :
    B (s+t) v = B s (B t v) := by
  refine d.induction_on (p := fun x => B (s+t) x = B s (B t x)) v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [h,h]
  refine d.induction_on (p := fun x => cfc (clock (s+t)) A x = B s (cfc (clock t) A x)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  have q : A (cfc (clock t) A w) = cfc (clock t) A (A w) :=
    DFunLike.congr_fun (commutes_clock a A (Commute.refl A) t).eq w
  rw [← q,h]
  exact DFunLike.congr_fun (clock_cfc_mul a s t).symm w

#print axioms OsReflection.extend_clock_commute
#print axioms OsReflection.extend_clock_add
end OsReflection
