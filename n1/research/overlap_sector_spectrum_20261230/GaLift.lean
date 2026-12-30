import GaOdd
import GaNormalize
import GaLiftClaim

/-!
# The full lifted operator also changes sign and has the same vacuum powers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {z B : T.H →L[ℂ] T.H}

theorem neg_lift (l : Lifts T z B) : Lifts T (-z) (-B) := by
  constructor
  · intro V f g a e v i w j
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,inner_neg_right,
      inner_neg_right,l.1 V f g a e v i w j]
  · intro v a
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,l.2 _ a]

theorem same_powers (s : Seed T) (k : Corner T z) (l : Lifts T z B) (n : ℕ) :
    (B ^ n) T.Ω = (z ^ n) T.Ω ∧ Fixed T ((z ^ n) T.Ω) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,ContinuousLinearMap.one_apply]
    exact ⟨rfl,s.vacuum_trans⟩
  | succ n ih =>
    rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ih.1]
    exact ⟨l.2 _ ih.2,k.1 _⟩

theorem lift : LiftClaim := by
  intro T M γ s g a h d j k G m E p z q
  have y := SectorValue.corner_value s g p q T.φ
  obtain ⟨B,⟨l,n,_⟩,_⟩ := isometry s _ y
  have r := conjugate_lift s g a h d m l
  have f := odd_moments s h j k G m E p z q
  rw [f.1] at r
  have e := lift_unique s r (neg_lift l)
  have u := fun i => (same_powers s y l i).1
  exact ⟨B,⟨l,n,e,powers e,u,fun i o => by rw [u,f.2.2.1 i o],orthogonal m e⟩,
    fun C w => lift_unique s w.1 l⟩

#print axioms SectorSymmetry.neg_lift
#print axioms SectorSymmetry.same_powers
#print axioms SectorSymmetry.lift
end SectorSymmetry
