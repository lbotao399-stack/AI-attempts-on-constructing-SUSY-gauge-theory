import SeaFilter.Flip

/-! Recombine the forward and reflected trace before taking any absolute values. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

include h in
theorem sum_axes (c : ℝ) (z : ℂ) :
    z * (response U m c : ℂ) =
      ∑ i : Fin 4, (z * Matrix.trace (forward U i * block U m c) +
        conj (conj z * Matrix.trace (forward U i * block U m c))) := by
  rw [block_axes h,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,starRingEnd_self_apply,← mul_add,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]

def gathered (s : ActualU1ResidualStage) (v : ℝ → ℂ) (V : Field s) : ℂ :=
  (sea s V : ℂ) * ∑ c ∈ spectrumRows V, v c * (response V s.mass c : ℂ)

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
include hs

theorem gather_eq (v : ℝ → ℂ) (V : Field s) :
    gathered s v V = ∑ i : Fin 4, (ft s i v V + conj (ft s i (dual v) V)) := by
  by_cases he : sea s V = 0
  · simp [gathered,ft,he]
  have ha := sea_active s hs he
  simp only [gathered,ft,insert,blocks ha,map_mul,Complex.conj_ofReal,← mul_add,
    ← Finset.mul_sum,map_sum,← Finset.sum_add_distrib,dual]
  simp_rw [sum_axes ha]
  rw [Finset.sum_comm]
  simp only [map_mul]

variable {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1)
include hv bv

theorem pair_ok (i : Fin 4) :
    Integrable (fun V => ft s i v V + conj (ft s i (dual v) V)) (links s) := by
  have hd : Measurable (dual v) := Complex.continuous_conj.measurable.comp hv
  have bd : ∀ c, ‖dual v c‖ ≤ 1 := fun c => by simpa [dual] using bv c
  have hi := ft_ok hs hd bd i
  refine (ft_ok hs hv bv i).add
    (Integrable.mono' hi.norm (Complex.continuous_conj.comp_aestronglyMeasurable
      hi.aestronglyMeasurable) ?_)
  filter_upwards with x
  simp

theorem gathered_ok : Integrable (gathered s v) (links s) := by
  rw [funext (gather_eq hs v)]
  exact integrable_finset_sum _ (fun i _ => pair_ok hs hv bv i)

#print axioms XuGap.SeaFilter.sum_axes
#print axioms XuGap.SeaFilter.gathered
#print axioms XuGap.SeaFilter.gather_eq
#print axioms XuGap.SeaFilter.pair_ok
#print axioms XuGap.SeaFilter.gathered_ok

end XuGap.SeaFilter
