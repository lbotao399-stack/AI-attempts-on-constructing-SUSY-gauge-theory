import XuGap.MagneticLandauFubini947
namespace XuGap.MagneticLandauFiniteFubini947
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.MagneticLandauFubini947
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
variable (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

def leftGroundFinite (ψ:I→X→ℂ) (f:X×Y→ℂ) (z:X×Y):ℂ :=
  ∑ i, groundLeft μ (ψ i) f z

def rightGroundFinite (χ:J→Y→ℂ) (f:X×Y→ℂ) (z:X×Y):ℂ :=
  ∑ j, groundRight ν (χ j) f z

/-- The finite Landau frame projectors on different coordinates commute
as actual integral kernels. Each original joint weighted kernel is
integrable; finite Fubini and explicit intermediate integrability justify
every sum through the outer fiber integral. -/
theorem finite_ground_projections_commute (ψ:I→X→ℂ) (χ:J→Y→ℂ) (f:X×Y→ℂ)
    (h:∀ i j, Integrable (fun z:X×Y => star (ψ i z.1)*star (χ j z.2)*f z) (μ.prod ν))
    (z:X×Y) :
    leftGroundFinite μ ψ (rightGroundFinite ν χ f) z =
      rightGroundFinite ν χ (leftGroundFinite μ ψ f) z := by
  have hleft (i:I) (j:J) : Integrable (fun x=>star (ψ i x) * groundRight ν (χ j) f (x,z.2)) μ := by
    let K : X×Y→ℂ := fun z => star (ψ i z.1)*star (χ j z.2)*f z
    have hK : Integrable (fun x => ∫ y,K (x,y) ∂ν) μ := (h i j).integral_prod_left
    have he : (fun x=>star (ψ i x) * groundRight ν (χ j) f (x,z.2)) =
        fun x=>χ j z.2*(∫ y,K (x,y) ∂ν) := by
      funext x
      unfold groundRight K
      rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    rw [he]
    exact hK.const_mul _
  have hright (i:I) (j:J) : Integrable (fun y=>star (χ j y) * groundLeft μ (ψ i) f (z.1,y)) ν := by
    let K : X×Y→ℂ := fun z => star (ψ i z.1)*star (χ j z.2)*f z
    have hK : Integrable (fun y => ∫ x,K (x,y) ∂μ) ν := (h i j).integral_prod_right
    have he : (fun y=>star (χ j y) * groundLeft μ (ψ i) f (z.1,y)) =
        fun y=>ψ i z.1*(∫ x,K (x,y) ∂μ) := by
      funext y
      unfold groundLeft K
      rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    rw [he]
    exact hK.const_mul _
  have hl (i:I) : groundLeft μ (ψ i) (rightGroundFinite ν χ f) z =
      ∑ j, groundLeft μ (ψ i) (groundRight ν (χ j) f) z := by
    unfold groundLeft rightGroundFinite
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun j _ => hleft i j),Finset.mul_sum]
  have hr (j:J) : groundRight ν (χ j) (leftGroundFinite μ ψ f) z =
      ∑ i, groundRight ν (χ j) (groundLeft μ (ψ i) f) z := by
    unfold groundRight leftGroundFinite
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => hright i j),Finset.mul_sum]
  unfold leftGroundFinite rightGroundFinite
  change (∑ i, groundLeft μ (ψ i) (rightGroundFinite ν χ f) z)=
    ∑ j, groundRight ν (χ j) (leftGroundFinite μ ψ f) z
  simp_rw [hl,hr,ground_projections_commute μ ν _ _ _ (h _ _) z]
  exact Finset.sum_comm

end
end XuGap.MagneticLandauFiniteFubini947
#print axioms XuGap.MagneticLandauFiniteFubini947.finite_ground_projections_commute
