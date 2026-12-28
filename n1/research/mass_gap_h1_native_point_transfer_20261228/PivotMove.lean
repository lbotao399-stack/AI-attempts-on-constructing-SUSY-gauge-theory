import D4Bridge.RegularRoots

/-! Move the pivot by a fixed left transformation and undo its action on the linear test. Neither the original field nor the pivot denominator is redefined. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {R : Subalgebra ℂ (Λ → ℂ)} {A : Λ →* Module.End ℂ V}
    (e : ∀ i j, regularPair R (fun g => B.matrix g (spinUnit i) j))
    (h : shearPolynomial B A)

omit [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ] in
theorem pair_constant (c : ℂ) : regularPair R (fun _ => c) :=
  ⟨R.algebraMap_mem c,R.algebraMap_mem (conj c)⟩

theorem apply_column (M : Module.End ℂ WeylPair) (x : WeylPair) :
    M x = x 0 • M (spinUnit 0) + x 1 • M (spinUnit 1) := by
  rw [← map_smul,← map_smul,← map_add,spinUnit_expansion]

include e in
theorem shifted_pair (l : Λ) (i j : Fin 2) :
    regularPair R (fun g => B.matrix (l*g) (spinUnit i) j) := by
  have z (g : Λ) : B.matrix (l*g) (spinUnit i) j =
      B.matrix g (spinUnit i) 0 * B.matrix l (spinUnit 0) j +
        B.matrix g (spinUnit i) 1 * B.matrix l (spinUnit 1) j := by
    rw [map_mul,Module.End.mul_apply,apply_column (B.matrix l)]
    rfl
  simp_rw [z]
  exact pair_add (pair_mul (e i 0) (pair_constant _)) (pair_mul (e i 1) (pair_constant _))

include e h in
theorem shifted_pivot (l : Λ) (v : V) (p : Module.Dual ℂ V) :
    validPivot R (fun g => p (A g v)) (absPivot (fun g => B.matrix (l*g) (spinUnit 0) 0)) := by
  have a := regular_reading h (fun g => l*g) v (p.comp (A l⁻¹))
    (shifted_pair e l 0 0) (shifted_pair e l 1 0) (shifted_pair e l 0 1)
  simpa only [LinearMap.comp_apply,← Module.End.mul_apply,← map_mul,inv_mul_cancel_left] using a

theorem move_pivot_second (B : SpinKinematics Z.action) (g : Λ) :
    B.matrix ((weylLift B)⁻¹*g) (spinUnit 0) 0 = B.matrix g (spinUnit 0) 1 := by
  have e (v : WeylPair) : B.matrix (weylLift B) v 1 = v 0 := by
    rw [apply_column,weyl_left,weyl_right]
    simp [spinUnit,Pi.single_apply]
  rw [← e (B.matrix ((weylLift B)⁻¹*g) (spinUnit 0)),← Module.End.mul_apply,← map_mul,
    mul_inv_cancel_left]

theorem move_pivot_sum (B : SpinKinematics Z.action) (g : Λ) :
    B.matrix (upperLift B 1*g) (spinUnit 0) 0 =
      B.matrix g (spinUnit 0) 0 + B.matrix g (spinUnit 0) 1 := by
  have e (v : WeylPair) : B.matrix (upperLift B 1) v 0 = v 0 + v 1 := by
    rw [upper_matrix,apply_column,upper_first,upper_second]
    simp [spinUnit,Pi.single_apply]
  rw [map_mul,Module.End.mul_apply,e]

#print axioms XuGap.NativeSchwartz.pair_constant
#print axioms XuGap.NativeSchwartz.apply_column
#print axioms XuGap.NativeSchwartz.shifted_pair
#print axioms XuGap.NativeSchwartz.shifted_pivot
#print axioms XuGap.NativeSchwartz.move_pivot_second
#print axioms XuGap.NativeSchwartz.move_pivot_sum
end XuGap.NativeSchwartz
