import XuGap.PeriodicTransport
import XuGap.FlatEnergy

/-!
# Wilson and half-overlap operators for the single-twist ensemble

The fixed collar gives the same squared Wilson lower bound on
the closed support. At the flat twisted field the bound is one.
-/

noncomputable section
open Matrix Set
open scoped Matrix.L2OpNorm Kronecker Quaternion
namespace XuGap

variable {n : ℕ} [NeZero n] {β : ℝ} {U : BoxGauge n}

def magneticShift (U : BoxGauge n) (i : Fin 4) : CBlock (FullSlot n) :=
  (1 : CBlock ChiralPair) ⊗ₖ plainShift U i

theorem magneticShift_unitary (U : BoxGauge n) (i : Fin 4) :
    magneticShift U i ∈ unitary _ := by
  have h := plainShift_unitary U i
  simp only [unitary.mem_iff, magneticShift, tensorStar, star_one, ← mul_kronecker_mul, one_mul,
    unitary.star_mul_self_of_mem h, unitary.mul_star_self_of_mem h, one_kronecker_one,
    and_self]

omit [NeZero n] in
theorem magneticShift_continuous (i : Fin 4) : Continuous (fun U : BoxGauge n => magneticShift U i) := by
  apply continuous_matrix
  intro a b
  have h : Continuous (fun U : BoxGauge n => plainShift U i a.2 b.2) :=
    (continuous_apply b.2).comp ((continuous_apply a.2).comp (plainShift_continuous _))
  exact continuous_const.mul h

omit [NeZero n] in
theorem magneticShift_real (U : BoxGauge n) (i : Fin 4) : barBlock (magneticShift U i) = magneticShift U i := by
  rw [magneticShift, tensorBar, barBlock_one,
    show barBlock (plainShift U i) = plainShift U i from Matrix.ext (plainShift_real U i)]

theorem magneticShift_liftSpin (U : BoxGauge n) (i : Fin 4) (A : CBlock ChiralPair) :
    Commute (magneticShift U i) (liftSpin n A) := by
  unfold Commute SemiconjBy magneticShift liftSpin
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one]

def magneticFrame (U : BoxGauge n) : SpinTransport (FullSlot n) := { physicalFrame U with
  step := magneticShift U
  step_unitary := magneticShift_unitary U
  step_spin i _ := magneticShift_liftSpin U i _
  step_grade i := magneticShift_liftSpin U i _ }

/-- Includes boundary configurations where the smooth density vanishes. -/
def magneticRegion (n : ℕ) [NeZero n] (β : ℝ) : Set (BoxGauge n) :=
  closure (Function.support (magneticDensity β))

theorem magneticRegion_closed : IsClosed (magneticRegion n β) := isClosed_closure

theorem magneticRegion_mem (h : magneticDensity β U ≠ 0) : U ∈ magneticRegion n β :=
  subset_closure h

theorem magneticRegion_flat : magneticBox n ∈ magneticRegion n β :=
  magneticRegion_mem (magneticDensity_flat_pos β).ne'

theorem magneticRegion_plaquette (hU : U ∈ magneticRegion n β)
    (x : BoxSite n) {i j : Fin 4} (hij : i ≠ j) :
    ‖spinDoublet (magneticSquare U x i j) - 1‖ ≤ 1 / 120 := by
  rw [← spinDoublet_one, ← spinDoublet_sub, spinDoublet_norm]
  have hc : Continuous fun V : BoxGauge n => ‖(magneticSquare V x i j : ℍ) - 1‖ :=
    ((continuous_subtype_val.comp (magneticSquare_continuous x i j)).sub continuous_const).norm
  exact closure_minimal (fun V hv => (magneticDensity_cap hv x i j hij).le)
    (isClosed_le hc continuous_const) hU

theorem magneticRegion_switch (hU : U ∈ magneticRegion n β) {i j : Fin 4} (hij : i ≠ j) :
    ‖plainShift U i * plainShift U j - plainShift U j * plainShift U i‖ ≤ 1 / 60 := by
  have hi := plainShift_continuous (n := n) i
  have hj := plainShift_continuous (n := n) j
  exact closure_minimal (fun _ h => plainShift_switch h hij)
    (isClosed_le ((hi.mul hj).sub (hj.mul hi)).norm continuous_const) hU

theorem magneticShift_exchange (U : BoxGauge n) (i j : Fin 4) :
    ‖magneticShift U i * magneticShift U j - magneticShift U j * magneticShift U i‖ ≤
    ‖plainShift U i * plainShift U j - plainShift U j * plainShift U i‖ := by
  rw [magneticShift, magneticShift, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, ← tensorSubRight]
  exact identity_kronecker_bound _

theorem magnetic_exchange (hU : U ∈ magneticRegion n β) (i j : Fin 4) (hij : i ≠ j) :
    exchangeBound ((magneticFrame U).step i) ((magneticFrame U).step j) (1 / 60) :=
  (magneticShift_exchange U i j).trans (magneticRegion_switch hU hij)

theorem magnetic_kernel_lower (hU : U ∈ magneticRegion n β) (v : SpinSpace (FullSlot n)) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      realForm v ((magneticFrame U).kernel * (magneticFrame U).kernel) := by
  simpa only [show (1 : ℝ) - 30 * (1 / 60) = 1 / 2 by norm_num] using
    (magneticFrame U).kernel_lower (magnetic_exchange hU) v

theorem magnetic_kernel_gap (hU : U ∈ magneticRegion n β)
    {r : ℝ} (hr : r ∈ spectrum ℝ (magneticFrame U).kernel) : 1 / 2 ≤ r ^ 2 := by
  simpa only [show (1 : ℝ) - 30 * (1 / 60) = 1 / 2 by norm_num] using
    (magneticFrame U).kernel_spectral (magnetic_exchange hU) hr

theorem magneticFlat_kernel_gap {r : ℝ}
    (hr : r ∈ spectrum ℝ (magneticFrame (magneticBox n)).kernel) : 1 ≤ r ^ 2 := by
  have h (i j : Fin 4) (_ : i ≠ j) :
      exchangeBound ((magneticFrame (magneticBox n)).step i)
        ((magneticFrame (magneticBox n)).step j) 0 :=
    (magneticShift_exchange (magneticBox n) i j).trans (plainShift_flat_switch i j)
  simpa only [mul_zero, sub_zero] using (magneticFrame (magneticBox n)).kernel_spectral h hr

def magneticOverlap (U : BoxGauge n) : CBlock (FullSlot n) := (magneticFrame U).halfOverlap

end XuGap

#print axioms XuGap.magneticShift_unitary
#print axioms XuGap.magneticShift_continuous
#print axioms XuGap.magneticShift_real
#print axioms XuGap.magneticShift_liftSpin
#print axioms XuGap.magneticRegion_closed
#print axioms XuGap.magneticRegion_mem
#print axioms XuGap.magneticRegion_flat
#print axioms XuGap.magneticRegion_plaquette
#print axioms XuGap.magneticRegion_switch
#print axioms XuGap.magneticShift_exchange
#print axioms XuGap.magnetic_exchange
#print axioms XuGap.magnetic_kernel_lower
#print axioms XuGap.magnetic_kernel_gap
#print axioms XuGap.magneticFlat_kernel_gap
