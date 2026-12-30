import FdSharpPair
import FdSharpTransport
import FdSharpMatrix

/-!
# Differentiating the integral covariance gives the weak time identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point
variable {S : MatrixForm T}

theorem weak_transport (b : SharpBound S) (c : ∀ t, Preserves S (clock t)) : WeakTime T S := by
  intro V f v w
  obtain ⟨N,m,q⟩ := b V
  have k := pair_derivative q f v w
  have j := profile_derivative q f v w
  have eq : (fun t : ℝ => S V (tr (-clock t) f) v w) =
      (fun t => S V f (T.U.move (clock t) v) (T.U.move (clock t) w)) := by
    funext t
    have a := c t V (tr (-clock t) f) v w
    change S V (tr (clock t) (tr (-clock t) f)) _ _ = _ at a
    rw [tr_tr,add_neg_cancel,Deriv.tr_zero] at a
    exact a.symm
  rw [eq] at j
  have e := j.unique k
  simp only [velocity,map_smul,LinearMap.smul_apply,map_smulₛₗ,smul_eq_mul,
    Complex.conj_I] at e
  rw [e]
  simp only [PoincareRep.energy,pow_one,LinearMap.add_apply,Module.End.one_apply,map_add]
  rw [mul_add,← mul_assoc,Complex.I_mul_I,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,
    one_mul,neg_one_mul]
  abel

theorem real_time_smear : SmearClaim := by
  intro T A q b
  obtain ⟨S,e⟩ := smear_matrix q b
  have j := smear_bound q b e
  have k := smear_time e
  exact ⟨S,⟨e,j,k,weak_transport j k,smear_star e,smear_move e⟩,fun G g => smear_unique g.1 e⟩

#print axioms FieldReconstruction.weak_transport
#print axioms FieldReconstruction.real_time_smear
end FieldReconstruction
