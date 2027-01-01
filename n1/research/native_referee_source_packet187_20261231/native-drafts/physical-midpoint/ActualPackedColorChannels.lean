import ActualWilsonHeatRows
import MidpointColorBinding

/-! Literal actual crossing color and spin channel rows on the two
fine Haar boundaries. No independent channel index on the two halves. -/
namespace Paper.ActualPackedColorChannels
open Matrix Complex Paper.ActualWilsonHeatRows Step18Aux.Boundary
open scoped ComplexConjugate
noncomputable section

abbrev SC := Fin 4 × Fin 3

def channel (P : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix (Fin 3) (Fin 3) ℂ)
    (a c : SC) : ℂ :=
  P a.1 c.1 * L a.2 c.2

theorem channel_contract (P : Matrix (Fin 4) (Fin 4) ℂ)
    (X Y : Matrix (Fin 3) (Fin 3) ℂ) (s t : Fin 4) (i j : Fin 3) :
    (∑ c : SC, channel P X (s,i) c * star (channel P Y (t,j) c)) =
      (P * Pᴴ : Matrix (Fin 4) (Fin 4) ℂ) s t * (∑ a, X i a * star (Y j a)) := by
  rw [Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [channel,Matrix.conjTranspose_apply,star_mul]
  ring

variable {N : ℕ+}

def wrapRow (a : Lattice N) (axis : Fin 4) (h : (a axis).val+1=N.val)
    (x : PField N axis) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i c => star (wrapColumn a axis h x c i)

def midRow (a : Lattice N) (axis : Fin 4) (h : 2*(a axis).val+2=N.val)
    (x : PField N axis) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i c => midplaneRow a axis h x i c

/-- Negative-to-positive wrap forward transporter, with exact shared
midpoint color basis and possibly different two half fields. -/
theorem wrap_row_binding (a : Lattice N) (axis : Fin 4) (h : (a axis).val+1=N.val)
    (G : BField N axis) (x y : PField N axis) (i j : Fin 3) :
    adjoint (fermionLinks (merge G x (reflectHalf N axis y)) (a,axis)) i j =
      ∑ c, wrapRow a axis h y i c * star (wrapRow a axis h x j c) := by
  rw [actual_wrap_cross_gram a axis h G x y i j]
  simp [wrapRow]

/-- Negative-to-positive internal crossing is the adjoint of the
positive-to-negative forward transporter, with the reversed half
variables as required by actual packed XY blocks. -/
theorem mid_backward_row_binding (a : Lattice N) (axis : Fin 4)
    (h : 2*(a axis).val+2=N.val) (G : BField N axis) (x y : PField N axis)
    (i j : Fin 3) :
    star (adjoint (fermionLinks (merge G x (reflectHalf N axis y)) (a,axis)) j i) =
      ∑ c, midRow a axis h y i c * star (midRow a axis h x j c) := by
  rw [actual_midplane_cross_gram a axis h G x y j i]
  simp only [star_sum,star_mul,star_star,midRow]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Literal spin/color channel sum at the WRAP entry (P^-).
The sign - is supplied by packed_wrap_entry on the negative row. -/
theorem wrap_channel (a : Lattice N) (h : (a 3).val+1=N.val)
    (G : BField N 3) (x y : PField N 3) (s t : Fin 4) (i j : Fin 3) :
    (∑ c : SC, channel (minusProj 3) (wrapRow a 3 h y) (s,i) c *
      star (channel (minusProj 3) (wrapRow a 3 h x) (t,j) c)) =
      minusProj 3 s t * adjoint (fermionLinks (merge G x (reflectHalf N 3 y)) (a,3)) i j := by
  rw [channel_contract,minusProj_star,minusProj_sq,wrap_row_binding a 3 h G x y i j]

/-- Literal spin/color channel sum at the INTERNAL exit (P^+).
This is the BACKWARD crossing with retimed AP minus. -/
theorem mid_exit_channel (a : Lattice N) (h : 2*(a 3).val+2=N.val)
    (G : BField N 3) (x y : PField N 3) (s t : Fin 4) (i j : Fin 3) :
    (∑ c : SC, channel (plusProj 3) (midRow a 3 h y) (s,i) c *
      star (channel (plusProj 3) (midRow a 3 h x) (t,j) c)) =
      plusProj 3 s t * star (adjoint (fermionLinks (merge G x (reflectHalf N 3 y)) (a,3)) j i) := by
  rw [channel_contract,plusProj_star,plusProj_sq,mid_backward_row_binding a 3 h G x y i j]

/-- Exact physical wrapped negative→positive packed block, with the
same common midpoint color channel. The spin transformation on the
negative row is R†; the physical forward coefficient is −ΓP^−. -/
theorem physical_wrap_packed_entry (a : Lattice N) (h : (a 3).val+1=N.val)
    (G : BField N 3) (x y : PField N 3) (s t : Fin 4) (i j : Fin 3) :
    (temporalRᴴ * (-(gammaFive * minusProj 3))) s t *
      adjoint (fermionLinks (merge G x (reflectHalf N 3 y)) (a,3)) i j =
      -(∑ c : SC, channel (minusProj 3) (wrapRow a 3 h y) (s,i) c *
        star (channel (minusProj 3) (wrapRow a 3 h x) (t,j) c)) := by
  rw [packed_wrap_entry,Matrix.neg_apply,neg_mul,wrap_channel]

/-- Exact internal exit packed negative→positive backward block. The
AP minus has changed the physical coefficient to +ΓP^+. The COLOR
matrix is the adjoint of the positive→negative forward transporter. -/
theorem physical_mid_exit_packed_entry (a : Lattice N) (h : 2*(a 3).val+2=N.val)
    (G : BField N 3) (x y : PField N 3) (s t : Fin 4) (i j : Fin 3) :
    (temporalRᴴ * (gammaFive * plusProj 3)) s t *
      star (adjoint (fermionLinks (merge G x (reflectHalf N 3 y)) (a,3)) j i) =
      -(∑ c : SC, channel (plusProj 3) (midRow a 3 h y) (s,i) c *
        star (channel (plusProj 3) (midRow a 3 h x) (t,j) c)) := by
  rw [packed_midpoint_exit,Matrix.neg_apply,neg_mul,mid_exit_channel]

end
end Paper.ActualPackedColorChannels
#print axioms Paper.ActualPackedColorChannels.wrap_channel
#print axioms Paper.ActualPackedColorChannels.mid_exit_channel

#print axioms Paper.ActualPackedColorChannels.physical_wrap_packed_entry
#print axioms Paper.ActualPackedColorChannels.physical_mid_exit_packed_entry
