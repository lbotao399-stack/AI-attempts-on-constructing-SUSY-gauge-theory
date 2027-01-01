import Su2Thermal.Gram

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Site.lean at 7b56eecdf. -/
section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace Thermal.SeaRoots
set_option maxHeartbeats 1400000
set_option maxRecDepth 4300
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : Shape}

abbrev Frames (n : Shape) := Site n → SU2

def gauge (g : Frames n) (U : Config n) : Config n :=
  fun e => g e.1 * U e * (g (advance e.1 e.2))⁻¹

def frame (g : Frames n) : Op n :=
  blockShift (Equiv.refl _) (fun x => fiberColor (adMatrix (g x)))

theorem cancel_left (g : Frames n) : star (frame g) * frame g = 1 := by
  apply blockShift_unitaryL
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryL,fiberColor_one]

theorem cancel_right (g : Frames n) : frame g * star (frame g) = 1 := by
  apply blockShift_unitaryR
  intro x
  rw [fiberColor_star,fiberColor_mul,adjoint_unitaryR,fiberColor_one]

theorem with_spin (g : Frames n) (A : SpinM) :
    frame g * liftSpin A = liftSpin A * frame g := by
  rw [frame,liftSpin_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_apply,fiber_spin_color_commute]

theorem shift_change (g : Frames n) (U : Config n) (μ : Fin 4) :
    shift (gauge g U) μ = frame g * shift U μ * star (frame g) := by
  rw [shift_block,shift_block,frame,blockShift_mul,blockShift_star,blockShift_mul]
  simp only [Equiv.trans_refl,Equiv.refl_trans,Equiv.refl_apply,Equiv.refl_symm,
    shiftFiber,gauge,adjoint_mul,adjoint_inverse,mul_smul_comm,smul_mul_assoc,
    fiberColor_star,fiberColor_mul]
  apply congrArg (blockShift (advancePerm μ))
  funext x
  simp only [shiftFiber,gauge,adjoint_mul,adjoint_inverse,advancePerm]
  rfl

end Thermal.SeaRoots
end
end

/-! Rectangular adaptation of n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Automorphism.lean at 7b56eecdf. -/
section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace Thermal.SeaRoots
set_option maxHeartbeats 1400000
set_option maxRecDepth 4300
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : Shape}
variable {k : Shape}

def turn (g : Frames k) : Op k ≃ₐ[ℂ] Op k where
  toFun X := frame g * X * star (frame g)
  invFun X := star (frame g) * X * frame g
  left_inv X := by dsimp only; rw [← mul_assoc,← mul_assoc,cancel_left,one_mul,mul_assoc,cancel_left,mul_one]
  right_inv X := by dsimp only; rw [← mul_assoc,← mul_assoc,cancel_right,one_mul,mul_assoc,cancel_right,mul_one]
  map_mul' X Y := by
    simp only [mul_assoc]
    rw [← mul_assoc (star (frame g)) (frame g),cancel_left,one_mul]
  map_add' X Y := by rw [mul_add,add_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,cancel_right]

theorem turn_star (g : Frames k) (X : Op k) : turn g (star X) = star (turn g X) := by
  change frame g * star X * star (frame g) = star (frame g * X * star (frame g))
  rw [star_mul,star_star,star_mul,mul_assoc]

theorem turn_spin (g : Frames k) (A : SpinM) : turn g (liftSpin A) = liftSpin A := by
  change frame g * liftSpin A * star (frame g) = _
  rw [with_spin,mul_assoc,cancel_right,mul_one]

theorem turn_sum (g : Frames k) (f : ℕ → Op k) :
    turn g (∑' j, f j) = ∑' j, turn g (f j) := by
  let T := (turn g).toLinearEquiv.toContinuousLinearEquiv
  exact T.map_tsum

theorem turn_one (g : Frames k) : turn g 1 = 1 := by
  change frame g * 1 * star (frame g) = 1
  rw [mul_one,cancel_right]

theorem turn_polarity (g : Frames k) (X : Op k) :
    turn g (polarity X) = polarity (turn g X) := by
  have hp (Y : Op k) (j : ℕ) : turn g (Y ^ j) = turn g Y ^ j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,turn_one]
    | succ i h => rw [pow_succ,map_mul,h,pow_succ]
  simp only [polarity,slack,map_mul,map_smul,turn_sum,hp,map_sub,turn_one]

end Thermal.SeaRoots
end
end

/-! Rectangular adaptation of n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Wilson.lean at 7b56eecdf. -/
section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace Thermal.SeaRoots
set_option maxHeartbeats 1400000
set_option maxRecDepth 4300
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : Shape}
variable (g : Frames n) (U : Config n)

theorem turn_shift (i : Fin 4) : turn g (shift U i) = shift (gauge g U) i :=
  (shift_change g U i).symm

theorem turn_wilson : turn g (wilsonH U) = wilsonH (gauge g U) := by
  simp only [wilsonH,wilsonX,wilsonLap,wilsonDiff,chir,map_mul,map_add,map_sum,
    map_sub,map_neg,turn_one,map_smul,turn_spin,turn_star,turn_shift]

theorem turn_overlap : turn g (overlap U) = overlap (gauge g U) := by
  simp only [overlap,chir,map_smul,map_add,turn_one,map_mul,turn_spin,turn_polarity,turn_wilson]

theorem turn_massive (m : ℝ) : turn g (massive U m) = massive (gauge g U) m := by
  simp only [massive,map_smul,map_add,turn_one,turn_overlap]

theorem turn_majorana (m : ℝ) :
    turn g (majoranaMatrix U m) = majoranaMatrix (gauge g U) m := by
  rw [majoranaMatrix,charge,map_mul,turn_spin,turn_massive]
  rfl

end Thermal.SeaRoots
end
end

/-! Rectangular adaptation of n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Collar.lean at 7b56eecdf. -/
section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace Thermal.SeaRoots
set_option maxHeartbeats 1400000
set_option maxRecDepth 4300
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : Shape}
open ActualU1GaugeAdmissionU01

theorem rotated_face (g : Frames n) (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquetteGroup (gauge g U) x i j = g x * plaquetteGroup U x i j * (g x)⁻¹ := by
  have e : advance (advance x i) j = advance (advance x j) i :=
    DFunLike.congr_fun (advancePerm_comm i j) x
  simp only [plaquetteGroup,gauge,e]
  group

theorem invariant_density (β : ℝ) (g : Frames n) (U : Config n) :
    gaugeDensity β (gauge g U) = gaugeDensity β U := by
  unfold gaugeDensity
  simp only [← plaquette_group_matrix,rotated_face,plaquetteWeight,rotated_collar,rotated_trace]

end Thermal.SeaRoots
end
end

/-! Rectangular adaptation of n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Orientation.lean at 7b56eecdf. -/
section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace Thermal.SeaRoots
set_option maxHeartbeats 1400000
set_option maxRecDepth 4300
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : Shape}
open ActualU2VacuumSign ActualU2ChargeOrientation

theorem frame_real (g : Frames n) : (frame g).map star = frame g := by
  ext i j
  by_cases a : j.1 = i.1 <;> by_cases b : i.2.1 = j.2.1 <;>
    simp [frame,blockShift,fiberColor,adMatrix,Matrix.kronecker,Matrix.kroneckerMap,
      Matrix.one_apply,a,b]

theorem frame_transpose (g : Frames n) : (star (frame g))ᵀ = frame g := by
  exact frame_real g

theorem turn_pf (g : Frames n) (X : Op n) :
    pfaffianOrdered (slotCount n) (orderedMatrix (turn g X)) =
      (orderedMatrix (star (frame g))).det * pfaffianOrdered (slotCount n) (orderedMatrix X) := by
  rw [← pf_congr_even (slotCount_even n),← ordered_transpose,← ordered_mul,
    ← ordered_mul,frame_transpose]
  rfl

theorem ordered_orientation (d : Geometry) (g : Frames d.n) :
    (orderedMatrix (star (frame g))).det = 1 := by
  have h := turn_pf g charge
  rw [charge,turn_spin] at h
  have hp := OriginalMeasure.charge_orientation (n:=d.n) d.even
  have e : pfaffianOrdered (slotCount d.n) (orderedMatrix (charge (n := d.n))) ≠ 0 := by
    intro hz
    rw [hz] at hp
    exact zero_ne_one hp
  exact mul_right_cancel₀ e (h.symm.trans (one_mul _).symm)

end Thermal.SeaRoots
end
end
