import ChargeLimit.ShiftDerivative
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! The bicommutant of a strongly continuous unitary translation
representation. Norm continuity of translations is neither imposed
nor used. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Rep (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : X → H ≃ₗᵢ[ℂ] H
  zero : ∀ v, U 0 v = v
  add : ∀ x y v, U (x+y) v = U x (U y v)
  cont : ∀ v, Continuous fun x => U x v

namespace Rep
variable (R : Rep H)

def op (x : X) : H →L[ℂ] H := (R.U x).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] lemma op_apply (x : X) (v : H) : R.op x v = R.U x v := rfl

lemma op_add (x y : X) : R.op (x+y) = R.op x * R.op y :=
  ContinuousLinearMap.ext (R.add x y)
lemma op_zero : R.op 0 = 1 := ContinuousLinearMap.ext R.zero

variable [CompleteSpace H]

lemma op_star (x : X) : star (R.op x) = R.op (-x) := by
  ext v
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rw [← (R.U x).inner_map_map (R.op (-x) v) w]
  simp only [op_apply,← R.add,add_neg_cancel,R.zero]

def commutant := StarSubalgebra.centralizer ℂ (Set.range R.op)
def algebra := StarSubalgebra.centralizer ℂ (R.commutant : Set (H →L[ℂ] H))

lemma mem_commutant {a : H →L[ℂ] H} :
    a ∈ R.commutant ↔ ∀ x, R.op x * a = a * R.op x := by
  rw [commutant,StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h x
    exact (h _ ⟨x,rfl⟩).1
  · rintro h _ ⟨x,rfl⟩
    exact ⟨h x,by rw [op_star,h]⟩

lemma mem_algebra {a : H →L[ℂ] H} :
    a ∈ R.algebra ↔ ∀ b ∈ R.commutant, b * a = a * b := by
  rw [algebra,StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h b hb => (h b hb).1,fun h b hb => ⟨h b hb,h _ (star_mem hb)⟩⟩

lemma op_mem (x : X) : R.op x ∈ R.algebra :=
  R.mem_algebra.mpr fun _ hb => (R.mem_commutant.mp hb x).symm

lemma subset_commutant : R.algebra ≤ R.commutant := by
  intro a ha
  refine R.mem_commutant.mpr fun x => R.mem_algebra.mp ha _ (R.mem_commutant.mpr ?_)
  intro y
  rw [← op_add,← op_add,add_comm]

instance : IsClosed (R.algebra : Set (H →L[ℂ] H)) := by
  rw [algebra,StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

instance : CommCStarAlgebra R.algebra where
  mul_comm a b := Subtype.ext (R.mem_algebra.mp b.property _ (R.subset_commutant a.property))

def unitary (x : X) : R.algebra := ⟨R.op x,R.op_mem x⟩

lemma unitary_zero : R.unitary 0 = 1 := Subtype.ext R.op_zero
lemma unitary_add (x y : X) : R.unitary (x+y) = R.unitary x * R.unitary y :=
  Subtype.ext (R.op_add x y)
lemma unitary_neg (x : X) : R.unitary (-x) = star (R.unitary x) := Subtype.ext (R.op_star x).symm

end Rep
end ChargeLimit.Spectral
