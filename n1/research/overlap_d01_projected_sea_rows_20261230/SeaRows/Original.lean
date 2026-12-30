import SeaRows.Law
import SeaRows.Source
import SeaRows.Energy

/-! Native ordered words as gauge-dependent readings. Only one end is centered. This transformation realizes the unscaled centered line even at unit mass. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open MeasureTheory ActualU2VacuumSign

def reduced (U : Config n) (f : Row n) : Row n := f ᵥ* (1 - overlap U)

def fields (U : Config n) (f g : Row n) : Fin 2 → Row n := ![reduced U f,g]

def sliced (U : Config n) (m : ℝ) (f g : Row n) (c : ℝ) :=
  fieldWord U m 2 (fields U (f ᵥ* heightProjection U c) g)

theorem order_two (U : Config n) (m : ℝ) (f : Fin 2 → Row n) :
    fieldWord U m 2 f = -leftSourceCoefficient U m 2 f := by
  rw [leftSourceCoefficient]
  norm_num

include h in
theorem actual_center (f g : Row n) :
    fieldWord U m 2 (fields U f g) = -(vacuum U m * line (center U m) f g) := by
  rw [order_two,fields,reduced,two_center h]

include h in
theorem actual_slice (f g : Row n) (c : ℝ) :
    sliced U m f g c = -(vacuum U m * piece U (center U m) f g c) := by
  rw [sliced,order_two,fields,reduced,projected_center h]

include h in
theorem sum_slice (f g : Row n) :
    ∑ c ∈ spectrumRows U, sliced U m f g c = fieldWord U m 2 (fields U f g) := by
  simp only [actual_slice h,Finset.sum_neg_distrib,← Finset.mul_sum,uncut,actual_center h]

theorem actual_sea (s : ActualU1ResidualStage) (U : Field s) :
    (sea s U : ℂ) = (gaugeDensity s.reference.beta U : ℂ) * vacuum U s.mass := by
  unfold sea
  rw [Complex.ofReal_mul]
  by_cases e : gaugeDensity s.reference.beta U = 0
  · simp [e]
  have hv : ((vacuum U s.mass).re : ℂ) = vacuum U s.mass := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,vacuum_im_zero _ U e]
  rw [hv]

theorem slice_density {s : ActualU1ResidualStage} (hs : 0 < s.rho) (U : Field s)
    (f g : Row s.reference.geometry.n) :
    gaugeDensity s.reference.beta U * (∑ c ∈ spectrumRows U, ‖sliced U s.mass f g c‖) =
      sea s U * variation U (center U s.mass) f g := by
  by_cases hu : gaugeDensity s.reference.beta U = 0
  · simp [hu,sea]
  have hv : ‖vacuum U s.mass‖ = (vacuum U s.mass).re := by
    have e : ((vacuum U s.mass).re : ℂ) = vacuum U s.mass := by
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im,vacuum_im_zero _ U hu]
    conv_lhs => rw [← e,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (oriented s hs _ hu)]
  simp only [actual_slice (stage_active s hs hu),norm_neg,norm_mul,hv,
    ← Finset.mul_sum,variation,sea,mul_assoc]

#print axioms XuGap.SeaRows.reduced
#print axioms XuGap.SeaRows.fields
#print axioms XuGap.SeaRows.sliced
#print axioms XuGap.SeaRows.order_two
#print axioms XuGap.SeaRows.actual_center
#print axioms XuGap.SeaRows.actual_slice
#print axioms XuGap.SeaRows.sum_slice
#print axioms XuGap.SeaRows.actual_sea
#print axioms XuGap.SeaRows.slice_density

end XuGap.SeaRows
