import LocalBounds.SixSamples
import LocalBounds.TransferExtension

/-!
# The six physical null directions have no common characteristic covector

The trilinear tensor used for interpolation here is the symbol times
the identity on the third slot. The resulting inverse is smooth on
the support of the annulus without a direction-by-direction division.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 175000
set_option maxRecDepth 5500

variable {L : Finset UniformGradient.Chart}

def Compose.symbolTensor (k : Momentum) : Tri Z :=
  LinearMap.mk₂ ℂ (fun u z => symbol u z k • (LinearMap.id : Z →ₗ[ℂ] Z))
    (by intro u v z; rw [← add_smul]; simp [symbol]; ring_nf)
    (by intro c u z; rw [smul_smul]; simp [symbol]; ring_nf)
    (by intro u z y; rw [← add_smul]; simp [symbol]; ring_nf)
    (by intro c u z; rw [smul_smul]; simp [symbol]; ring_nf)

theorem Compose.six_separate (p : Probe L) {k : Momentum} (hk : k ≠ 0) :
    ∃ i, rayCoordinate (sixAt p i).spinor k ≠ 0 := by
  by_contra! h
  have hd (i : Fin 6) : diag (symbolTensor k) (sixAt p i).spinor ∈ (⊥ : Submodule ℂ Z) := by
    let z := (sixAt p i).spinor
    change ray z k • z ∈ (⊥ : Submodule ℂ Z)
    rw [← ray_coordinate,h i,Complex.ofReal_zero,zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨z,hz⟩ := some_ray hk
  have b := six_span p _ _ hd (bar z) z
  change ray z k • z ∈ (⊥ : Submodule ℂ Z) at b
  have hz₀ := (smul_eq_zero.mp (show ray z k • z = 0 from b)).resolve_left hz
  apply hz
  simp [hz₀,ray,bar,symbol]

def Compose.raySquare (p : Probe L) (k : Momentum) : ℂ :=
  ∑ i, (rayCoordinate (sixAt p i).spinor k : ℂ)^2

theorem Compose.square_nonzero (p : Probe L) {k : Momentum} (hk : k ≠ 0) :
    raySquare p k ≠ 0 := by
  obtain ⟨i,hi⟩ := six_separate p hk
  have h : 0 < ∑ j, (rayCoordinate (sixAt p j).spinor k)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  simpa only [raySquare,Complex.ofReal_sum,Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr h.ne'

theorem Compose.square_smooth (p : Probe L) : ContDiff ℝ ∞ (raySquare p) := by
  unfold raySquare
  exact ContDiff.sum (fun i _ =>
    (Complex.ofRealCLM.contDiff.comp (rayCoordinate (sixAt p i).spinor).contDiff).pow 2)

def Compose.rayPartition (p : Probe L) (i : Fin 6) : CompactTransfer where
  f k := shell.f k * (rayCoordinate (sixAt p i).spinor k : ℂ) * (raySquare p k)⁻¹
  compact := shell.compact.mul_right.mul_right
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k ∈ tsupport shell.f
    · have h : k ≠ 0 := fun e => shell_off_origin (e ▸ hk)
      have hd : ContDiff ℝ ∞ (fun k => (rayCoordinate (sixAt p i).spinor k : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (rayCoordinate _).contDiff
      exact (shell.smooth.mul hd).contDiffAt.mul
        ((square_smooth p).contDiffAt.inv (square_nonzero p h))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hk] with y hy
      change shell.f y = 0 at hy
      rw [hy,zero_mul,zero_mul]

theorem Compose.partition_rays (p : Probe L) (k : Momentum) :
    ∑ i, (rayPartition p i).f k * (rayCoordinate (sixAt p i).spinor k : ℂ) = shell.f k := by
  by_cases h : k = 0
  · have hz : shell.f k = 0 := by
      subst k
      exact Classical.byContradiction (fun h => shell_off_origin (subset_tsupport _ h))
    simp only [rayPartition,hz,zero_mul,Finset.sum_const_zero]
  calc
    _ = (shell.f k * (raySquare p k)⁻¹) * raySquare p k := by
      conv_rhs => rw [show raySquare p k = ∑ i, (rayCoordinate (sixAt p i).spinor k : ℂ)^2 from rfl]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rayPartition,raySquare]
      ring
    _ = _ := by rw [mul_assoc,inv_mul_cancel₀ (square_nonzero p h),mul_one]

#print axioms XuGap.Compose.six_separate
#print axioms XuGap.Compose.square_nonzero
#print axioms XuGap.Compose.square_smooth
#print axioms XuGap.Compose.partition_rays
end XuGap
