import ActualMidpointSameHalf
import MidpointCrossing432

/-! Literal target heat matrix in native varying-midpoint coordinates.
No extra equality of the independent half fields is assumed. -/
namespace Paper.ActualMidpointPackedXY
open Matrix Complex Step18Aux.Boundary
open Paper.ActualWilsonHeatRows Paper.ActualMidReflection
open Paper.ActualPackedColorChannels Paper.ActualMidpointRawBlock
open Paper.ActualMidpointDiagonalBlock Paper.ActualMidpointAssembleCross
open Paper.ActualMidpointSameHalf TwistedVacuum
noncomputable section
variable {N : ℕ+}

/-- The physical entry of the unitary similarity by the site reflection
and by R on the negative spin carrier. -/
def physicalPacked (P : ℕ) (H : FieldOp N) :
    Matrix (Bool × HalfRow (N:=N) P) (Bool × HalfRow (N:=N) P) ℂ :=
  fun i j =>
    if i.1 then
      if j.1 then
        spinConj (spinBlock H (midReflect 3 i.2.1.val)
          (midReflect 3 j.2.1.val) i.2.2.2 j.2.2.2) i.2.2.1 j.2.2.1
      else
        ∑ u : Fin 4, temporalRᴴ i.2.2.1 u *
          H (midReflect 3 i.2.1.val,u,i.2.2.2) (j.2.1.val,j.2.2.1,j.2.2.2)
    else
      if j.1 then
        ∑ u : Fin 4, H (i.2.1.val,i.2.2.1,i.2.2.2)
          (midReflect 3 j.2.1.val,u,j.2.2.2) * temporalR u j.2.2.1
      else H (i.2.1.val,i.2.2.1,i.2.2.2) (j.2.1.val,j.2.2.1,j.2.2.2)

theorem actual_positive_negative_adjoint (P : ℕ) (H : FieldOp N)
    (hH : H.IsHermitian) (p q : HalfRow (N:=N) P) :
    physicalPacked P H (false,p) (true,q) =
      star (physicalPacked P H (true,q) (false,p)) := by
  simp only [physicalPacked, Bool.false_eq_true, if_false, if_pos rfl,
    star_sum,star_mul,Matrix.conjTranspose_apply,star_star]
  apply Finset.sum_congr rfl
  intro u _
  have hw := congrFun (congrFun hH
    (p.1.val,p.2.1,p.2.2)) (midReflect 3 q.1.val,u,q.2.2)
  change star (H (midReflect 3 q.1.val,u,q.2.2) (p.1.val,p.2.1,p.2.2)) =
    H (p.1.val,p.2.1,p.2.2) (midReflect 3 q.1.val,u,q.2.2) at hw
  rw [hw]

/-- Actual full packed generator is the original native varying-midpoint
matrix, with physical H_x and H_y and the two distinct shared channels.
The only supplied H condition is actual Hermiticity (already available
from the literal author frame on cutoff-admitted U). -/
theorem actual_physical_packedXY (P : ℕ) (hP : 0<P) (hN : N.val=2*P)
    (G : BField N 3) (f g : PField N 3)
    (hH : (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))).IsHermitian) :
    physicalPacked P (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))) =
    packedXY (physicalHalfH P G f) (physicalHalfH P G g)
      (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
      (edgeRow P hP hN f) (edgeRow P hP hN g) := by
  classical
  ext i j
  rcases i with ⟨k,p⟩
  rcases j with ⟨l,q⟩
  cases k <;> cases l
  · simpa [physicalPacked,packedXY] using positive_block P hP hN G f g p q
  · rw [actual_positive_negative_adjoint P _ hH p q]
    have h := physical_cross_all_channels P hP hN G f g q.1 p.1 q.2.1 p.2.1 q.2.2 p.2.2
    have h' : physicalPacked P (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))) (true,q) (false,p) =
        -gramXY (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
          (edgeRow P hP hN g) (edgeRow P hP hN f) q p := by
      simpa [physicalPacked,packedCross,gramXY] using h
    rw [h',star_neg,gramXY_adjoint]
    rfl
  · simpa [physicalPacked,packedXY,gramXY,packedCross] using
      physical_cross_all_channels P hP hN G f g p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2
  · simpa [physicalPacked,packedXY] using negative_block P hP hN G f g p q

/-- On nonzero actual physical weight, the remaining physical
Hermiticity condition is discharged by the literal author Step02. -/
theorem actual_physical_packedXY_on_support (P : ℕ) (hP : 0<P)
    (hN : N.val=2*P) (w : Weight N) (G : BField N 3)
    (f g : PField N 3) (hw : w.density (merge G f (reflectHalf N 3 g)) ≠ 0) :
    physicalPacked P (hermitianWilson (retimedCut P 3)
      (fermionLinks (merge G f (reflectHalf N 3 g)))) =
    packedXY (physicalHalfH P G f) (physicalHalfH P G g)
      (fun _ : EdgeChannel (N:=N) P => (1:ℝ))
      (edgeRow P hP hN f) (edgeRow P hP hN g) :=
  actual_physical_packedXY P hP hN G f g
    (step02 (retimedCut P 3) _ (w.regular _ hw)).1

end
end Paper.ActualMidpointPackedXY
#print axioms Paper.ActualMidpointPackedXY.actual_physical_packedXY

#print axioms Paper.ActualMidpointPackedXY.actual_physical_packedXY_on_support
