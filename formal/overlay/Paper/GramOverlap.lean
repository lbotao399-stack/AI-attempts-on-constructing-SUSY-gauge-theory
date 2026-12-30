import Paper.GramDet
import Paper.Partition

/-! # The Gram determinant of the physical adjoint overlap

This is the bare, undisplaced matrix A in November (121.1).
The identity at index zero extends through massless zeros. -/

namespace Paper.Occupied
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}

def plus (N : ℕ+) : FieldOp N := (1/2:ℝ) • (1+onSpin gammaFive)

lemma plus_sq (N : ℕ+) : plus N * plus N=plus N := by
  have t : (onSpin (N:=N) gammaFive)*(onSpin gammaFive)=1 := by
    rw [spin_mul,five_sq,spin_one]
  rw [plus,smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,t]
  module

lemma plus_star (N : ℕ+) : star (plus N)=plus N := by
  rw [plus,star_smul,star_trivial,star_add,star_one]
  have h : IsSelfAdjoint (onSpin (N:=N) gammaFive) := five_hermitian
  rw [h.star_eq]

variable (cut : Lattice N) (U : GaugeField N) (r : Regular U)
include r

lemma split :
    overlap cut U = plus N * positivePart cut U + (1-plus N)*(1-positivePart cut U) := by
  rw [← overlap_is cut U r,overlap_split]
  let P := positivePart cut U
  let G := onSpin (N:=N) gammaFive
  change (1/2:ℝ) • (1-G)+G*P=(1/2:ℝ) • (1+G)*P+(1-(1/2:ℝ) • (1+G))*(1-P)
  rw [sub_mul,one_mul,smul_mul_assoc,smul_mul_assoc,mul_sub,add_mul,one_mul,mul_one]
  module

lemma rank_balance : latticeIndex cut U = trace (plus N)-trace (positivePart cut U) := by
  have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U r)
  rw [index_rank cut U r,← YM.CF.Index.Section.trace_rank s.projection.isIdempotentElem,
    plus,trace_smul,trace_add,Complex.real_smul]
  push_cast
  change _ - trace (positivePart cut U) = _ - trace (positivePart cut U)
  ring

theorem gram (z : latticeIndex cut U = 0) :
    let A := plus N * positivePart cut U
    det (A * star A + (1-plus N))=gluinoIntegral cut U 0 0 ^ 2 := by
  intro A
  have s : IsStarProjection (positivePart cut U) :=
    (YM.CF.Lat.band adjointHom U cut (plaq_regular U r)).projection
  have t := sub_eq_zero.mp ((rank_balance cut U r).symm.trans z)
  rw [show A=plus N * positivePart cut U from rfl,star_mul,plus_star,s.isSelfAdjoint.star_eq,
    ← mul_assoc,mul_assoc (plus N) _ (positivePart cut U),s.isIdempotentElem.eq,
    gluino_sq cut U r,massless]
  exact det_eq _ _ _ s.isIdempotentElem.eq (plus_sq N) t.symm (split cut U r)

omit r in
theorem free :
    let A := plus N * positivePart cut (trivialField N)
    0 < det (A * star A + (1-plus N)) := by
  dsimp only
  rw [gram cut _ trivial_regular (index_free cut)]
  exact pow_pos (gluino_free cut) _

end
end Paper.Occupied
