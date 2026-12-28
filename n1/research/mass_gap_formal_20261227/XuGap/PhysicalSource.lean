import XuGap.SourceGrouping
import XuGap.VacuumLaw

/-!
# The physical insertion on a single field

The matrix columns of a source row are always the full spin,
site and colour space. Reindex the columns in exactly the same
order as the rows and columns of the Majorana matrix.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {L P : Type*} [Fintype L] [Fintype P] {n : ℕ} [NeZero n]

def orderedInsertion (e : (L ⊕ P) ≃ MajoranaPairs n)
    (A : CBlock (FullSlot n)) (B : Matrix (Paired L) (FullSlot n) ℂ) : ℂ :=
  groupedTop e (A.submatrix (physicalOrder n) (physicalOrder n))
    (B.submatrix id (physicalOrder n))

theorem orderedInsertion_independent (e f : (L ⊕ P) ≃ MajoranaPairs n)
    (A : CBlock (FullSlot n)) (B : Matrix (Paired L) (FullSlot n) ℂ) :
    orderedInsertion e A B = orderedInsertion f A B :=
  groupedTop_independent _ _ _ _

theorem orderedInsertion_vacuum [IsEmpty L] (A : CBlock (FullSlot n))
    (B : Matrix (Paired L) (FullSlot n) ℂ) :
    orderedInsertion (emptySum L (MajoranaPairs n)) A B = orientedPf A :=
  groupedTop_vacuum _ _

theorem orderedInsertion_saturated [IsEmpty P] (A : CBlock (FullSlot n))
    (B : Matrix (Paired (MajoranaPairs n)) (FullSlot n) ℂ) :
    orderedInsertion (sumEmpty (MajoranaPairs n) P) A B =
      (B.submatrix id (physicalOrder n)).det :=
  groupedTop_saturated _ _

def allCoordinates (n : ℕ) [NeZero n] :
    Matrix (Paired (MajoranaPairs n)) (FullSlot n) ℂ :=
  (1 : CBlock (FullSlot n)).submatrix (physicalOrder n) id

theorem orderedInsertion_all (A : CBlock (FullSlot n)) :
    orderedInsertion (sumEmpty (MajoranaPairs n) (Fin 0)) A (allCoordinates n) = 1 := by
  rw [orderedInsertion_saturated, allCoordinates]
  change ((1 : CBlock (FullSlot n)).submatrix (physicalOrder n) (physicalOrder n)).det = 1
  rw [det_submatrix_equiv_self, det_one]

theorem orderedInsertion_continuous {X : Type*} [TopologicalSpace X]
    (e : (L ⊕ P) ≃ MajoranaPairs n) {A : X → CBlock (FullSlot n)}
    {B : X → Matrix (Paired L) (FullSlot n) ℂ} (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => orderedInsertion e (A x) (B x)) :=
  sourceTop_continuous (groupedSlots e) (ha.matrix_submatrix _ _) (hb.matrix_submatrix _ _)

variable [DecidableEq L] [DecidableEq P]

theorem orderedInsertion_congruence (e : (L ⊕ P) ≃ MajoranaPairs n)
    (A Y : CBlock (FullSlot n)) (B : Matrix (Paired L) (FullSlot n) ℂ) :
    orderedInsertion e (Yᵀ * A * Y) (B * Y) = orderedInsertion e A B * Y.det := by
  let f := physicalOrder n
  unfold orderedInsertion groupedTop
  rw [submatrix_mul _ _ _ f _ f.bijective, submatrix_mul _ _ _ f _ f.bijective,
    ← transpose_submatrix, submatrix_mul _ _ _ f _ f.bijective, sourceTop_change,
    det_submatrix_equiv_self]

theorem orderedInsertion_gauge (e : (L ⊕ P) ≃ MajoranaPairs n)
    (g : BoxSite n → GaugeSU) (U : BoxGauge n) (m : ℝ)
    (B : Matrix (Paired L) (FullSlot n) ℂ) :
    orderedInsertion e (majoranaMatrix (gaugeChange g U) m) (B * (fullGauge g)ᵀ) =
      orderedInsertion e (majoranaMatrix U m) B := by
  have h := orderedInsertion_congruence e (majoranaMatrix (gaugeChange g U) m)
    (fullGauge g) (B * (fullGauge g)ᵀ)
  rw [majoranaMatrix_gauge, fullGauge_det, mul_one, Matrix.mul_assoc,
    fullGauge_transpose, unitary.star_mul_self_of_mem (fullGauge_unitary g),
    Matrix.mul_one] at h
  rw [fullGauge_transpose]
  exact h.symm

end XuGap

#print axioms XuGap.orderedInsertion_independent
#print axioms XuGap.orderedInsertion_vacuum
#print axioms XuGap.orderedInsertion_saturated
#print axioms XuGap.orderedInsertion_all
#print axioms XuGap.orderedInsertion_continuous
#print axioms XuGap.orderedInsertion_congruence
#print axioms XuGap.orderedInsertion_gauge
