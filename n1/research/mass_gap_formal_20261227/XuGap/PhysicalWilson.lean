import XuGap.PhysicalTransport
import XuGap.WilsonEnergy
import XuGap.FundamentalDoublet

/-!
# A Wilson bound on the entire closed support of the link weight

There is no external frame, gap or measure premise here. The
hypothesis on the input is membership in the closed support of
the explicit weight constructed from the Haar integral.
-/

noncomputable section
open Matrix Set
open scoped Matrix.L2OpNorm Kronecker Quaternion
namespace XuGap

variable {n : ℕ} [NeZero n] {β : ℝ} {U : BoxGauge n}

/-- Includes boundary configurations where the smooth density vanishes. -/
def gaugeRegion (n : ℕ) [NeZero n] (β : ℝ) : Set (BoxGauge n) :=
  closure (Function.support (gaugeDensity β))

theorem gaugeRegion_closed : IsClosed (gaugeRegion n β) := isClosed_closure

theorem gaugeRegion_mem (h : gaugeDensity β U ≠ 0) : U ∈ gaugeRegion n β :=
  subset_closure h

theorem gaugeRegion_one : (1 : BoxGauge n) ∈ gaugeRegion n β :=
  gaugeRegion_mem (gaugeDensity_one_pos β).ne'

theorem gaugeRegion_plaquette (hU : U ∈ gaugeRegion n β)
    (x : BoxSite n) {i j : Fin 4} (hij : i ≠ j) :
    ‖spinDoublet (squarePath U x i j) - 1‖ ≤ 1 / 120 := by
  rw [← spinDoublet_one, ← spinDoublet_sub, spinDoublet_norm]
  have hc : Continuous fun V : BoxGauge n => ‖(squarePath V x i j : ℍ) - 1‖ :=
    ((continuous_subtype_val.comp (squarePath_continuous x i j)).sub continuous_const).norm
  exact closure_minimal (fun V hv => (gaugeDensity_cap hv x i j hij).le)
    (isClosed_le hc continuous_const) hU

theorem gaugeRegion_switch (hU : U ∈ gaugeRegion n β) {i j : Fin 4} (hij : i ≠ j) :
    ‖adjShift U i * adjShift U j - adjShift U j * adjShift U i‖ ≤ 1 / 60 := by
  have hi := adjShift_continuous (n := n) i
  have hj := adjShift_continuous (n := n) j
  exact closure_minimal (fun _ h => adjShift_switch h hij)
    (isClosed_le ((hi.mul hj).sub (hj.mul hi)).norm continuous_const) hU

theorem fullShift_exchange (U : BoxGauge n) (i j : Fin 4) :
    ‖fullShift U i * fullShift U j - fullShift U j * fullShift U i‖ ≤
    ‖adjShift U i * adjShift U j - adjShift U j * adjShift U i‖ := by
  rw [fullShift, fullShift, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, ← tensorSubRight]
  exact identity_kronecker_bound _

theorem physical_exchange (hU : U ∈ gaugeRegion n β) (i j : Fin 4) (hij : i ≠ j) :
    exchangeBound ((physicalFrame U).step i) ((physicalFrame U).step j) (1 / 60) :=
  (fullShift_exchange U i j).trans (gaugeRegion_switch hU hij)

theorem physical_kernel_lower (hU : U ∈ gaugeRegion n β) (v : SpinSpace (FullSlot n)) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      realForm v ((physicalFrame U).kernel * (physicalFrame U).kernel) := by
  simpa only [show (1 : ℝ) - 30 * (1 / 60) = 1 / 2 by norm_num] using
    (physicalFrame U).kernel_lower (physical_exchange hU) v

theorem physical_kernel_gap (hU : U ∈ gaugeRegion n β)
    {r : ℝ} (hr : r ∈ spectrum ℝ (physicalFrame U).kernel) : 1 / 2 ≤ r ^ 2 := by
  simpa only [show (1 : ℝ) - 30 * (1 / 60) = 1 / 2 by norm_num] using
    (physicalFrame U).kernel_spectral (physical_exchange hU) hr

theorem free_kernel_gap {r : ℝ}
    (hr : r ∈ spectrum ℝ (physicalFrame (1 : BoxGauge n)).kernel) : 1 ≤ r ^ 2 := by
  have h (i j : Fin 4) (_ : i ≠ j) :
      exchangeBound ((physicalFrame (1 : BoxGauge n)).step i)
        ((physicalFrame (1 : BoxGauge n)).step j) 0 :=
    (fullShift_exchange 1 i j).trans (adjShift_flat_switch i j)
  simpa only [mul_zero, sub_zero] using (physicalFrame 1).kernel_spectral h hr

end XuGap

#print axioms XuGap.gaugeRegion_closed
#print axioms XuGap.gaugeRegion_mem
#print axioms XuGap.gaugeRegion_one
#print axioms XuGap.gaugeRegion_plaquette
#print axioms XuGap.gaugeRegion_switch
#print axioms XuGap.fullShift_exchange
#print axioms XuGap.physical_exchange
#print axioms XuGap.physical_kernel_lower
#print axioms XuGap.physical_kernel_gap
#print axioms XuGap.free_kernel_gap
