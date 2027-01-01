import ActualCompleteOccupiedRectangularObservation
import XuGap.ActualStationaryLiteralPathInverseRead948

/-! Actual compatible occupied Gram is the one used for BOTH
the rooted logarithm contour and the rectangular transfer at zero.
The literal path seed/residual must be the original Curvature
complete grouped read roster; their registration remains a source
premise. This client does not manufacture a path from a matrix. -/
noncomputable section
namespace XuGap.ActualCompleteOccupiedGramPathRead
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectangularRows948
open XuGap.ActualStationaryRectangularCompression948
open XuGap.ActualStationaryLiteralPathFamily948
open XuGap.ActualStationaryLiteralPathNeumann948
open XuGap.ActualStationaryLiteralPathInverseRead948

variable {F G J M S K L:Type} [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [DecidableEq S]

def actualOccupiedGram (AF:Matrix J F ℂ) (B:Matrix F F ℂ)
    (AG:Matrix J G ℂ) (P0:Matrix F F ℂ) (H:Matrix G G ℂ):Matrix J J ℂ :=
  leftGram (transitionRow AF B AG * occupiedPair P0 H)

def actualShiftedGram (AF:Matrix J F ℂ) (B:Matrix F F ℂ)
    (AG:Matrix J G ℂ) (P0:Matrix F F ℂ) (H:Matrix G G ℂ)
    (z:ℂ):Matrix J J ℂ :=
  actualOccupiedGram AF B AG P0 H - z • 1

/-- Each contour value reads the actual shifted Gram inverse with
its original complete path roster; the estimate is per rooted row
and column, not only on the already collapsed matrix. -/
theorem actual_occupied_contour_read
    (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P0:Matrix F F ℂ) (H:Matrix G G ℂ) (z:ℂ)
    (Seed:LiteralPath J M K S 0) (E:LiteralPath J M L S 0)
    (a C ρ:ℝ) (ha:0≤a) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hSeed:bound Seed a C) (hE:bound E a ρ) (u:M→ℂ)
    (hResidual: actualShiftedGram AF B AG P0 H z * Seed.source.read u
      =1-E.source.read u):
    let A:=neumannPaths Seed E
    bound A a (C/(1-ρ)) ∧
      actualShiftedGram AF B AG P0 H z * A.source.read u=1 ∧
      A.source.read u * actualShiftedGram AF B AG P0 H z=1 :=by
  exact ⟨actual_neumann_budget Seed E a C ρ hC hρ hρ1 hSeed hE,
    actual_same_inverse Seed E a C ρ ha hC hρ hρ1 hSeed hE u _ hResidual⟩

/-- At zero the same complete roster is the Q in the real occupied
rectangular rows. No independently fitted inverse enters K or T. -/
theorem actual_occupied_zero_rows
    (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P0:Matrix F F ℂ) (H:Matrix G G ℂ)
    (Seed:LiteralPath J M K S 0) (E:LiteralPath J M L S 0)
    (a C ρ:ℝ) (ha:0≤a) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hSeed:bound Seed a C) (hE:bound E a ρ) (u:M→ℂ)
    (hResidual: actualOccupiedGram AF B AG P0 H * Seed.source.read u
      =1-E.source.read u)
    (Q:Matrix J J ℂ) (hQ:actualOccupiedGram AF B AG P0 H * Q=1):
    compressedRows AF B AG P0 H ((neumannPaths Seed E).source.read u)
    =compressedRows AF B AG P0 H Q :=by
  let Z:=actualOccupiedGram AF B AG P0 H
  let R:=(neumannPaths Seed E).source.read u
  obtain ⟨_,hr⟩:=actual_same_inverse Seed E a C ρ ha hC hρ hρ1 hSeed hE u Z hResidual
  have heq:R=Q:=by
    calc
      R=R*1:=(Matrix.mul_one R).symm
      _=R*(Z*Q):=by rw [hQ]
      _=(R*Z)*Q:=(Matrix.mul_assoc R Z Q).symm
      _=Q:=by rw [hr,Matrix.one_mul]
  change compressedRows AF B AG P0 H R=compressedRows AF B AG P0 H Q
  rw [heq]

end XuGap.ActualCompleteOccupiedGramPathRead
end
#print axioms XuGap.ActualCompleteOccupiedGramPathRead.actual_occupied_contour_read
#print axioms XuGap.ActualCompleteOccupiedGramPathRead.actual_occupied_zero_rows
