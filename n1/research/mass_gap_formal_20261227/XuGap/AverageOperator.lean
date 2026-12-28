import XuGap.WeakVariation
import XuGap.ShortSeed

/-!
# Time averages in the strong operator topology

The integral is taken after evaluation on each vector. Its norm
bound follows from the same scalar majorant for all unit vectors.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (r : ℝ) (A : H →L[ℂ] H)

def JointSpectrum.timeOrbit (t : ℝ) := S.transport ((t*r) • axis 0) A

theorem JointSpectrum.timeOrbit_bound (v : H) (t : ℝ) :
    ‖S.timeOrbit r A t v‖ ≤ ‖A‖ * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (S.transport_bound _ A) v

theorem JointSpectrum.timeOrbit_cont (v : H) :
    Continuous (fun t => S.timeOrbit r A t v) :=
  (S.transport_cont A v).comp (show Continuous (fun t : ℝ => (t*r) • axis 0) by fun_prop)

variable (f : TimeTest)

theorem JointSpectrum.average_int (v : H) :
    Integrable (fun t => f t • S.timeOrbit r A t v) :=
  smear_integrable volume f (S.timeOrbit_cont r A v) (S.timeOrbit_bound r A v)

theorem JointSpectrum.weak_int (u v : H) :
    Integrable (fun t => f t * ⟪u,S.timeOrbit r A t v⟫_ℂ) :=
  smear_integrable volume f (continuous_const.inner (S.timeOrbit_cont r A v))
    (fun t => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (S.timeOrbit_bound r A v t) (norm_nonneg u)))

def JointSpectrum.averageMap : H →ₗ[ℂ] H where
  toFun v := ∫ t, f t • S.timeOrbit r A t v
  map_add' u v := by
    simp_rw [map_add,smul_add]
    exact integral_add (S.average_int r A f u) (S.average_int r A f v)
  map_smul' c v := by
    simp only [map_smul,RingHom.id_apply]
    simp_rw [smul_comm (f _) c]
    exact integral_smul _ _

def JointSpectrum.average : H →L[ℂ] H :=
  (S.averageMap r A f).mkContinuous ((∫ t, ‖f t‖)*‖A‖) (fun v => by
    rw [mul_assoc]
    exact convolution_L1 volume f f.integrable (S.timeOrbit_bound r A v))

theorem JointSpectrum.average_apply (v : H) :
    S.average r A f v = ∫ t, f t • S.timeOrbit r A t v := rfl

theorem JointSpectrum.average_bound :
    ‖S.average r A f‖ ≤ (∫ t, ‖f t‖)*‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [mul_assoc]
  exact convolution_L1 volume f f.integrable (S.timeOrbit_bound r A v)

variable [CompleteSpace H]

theorem JointSpectrum.average_inner (u v : H) :
    ⟪u,S.average r A f v⟫_ℂ = ∫ t, f t * ⟪u,S.timeOrbit r A t v⟫_ℂ := by
  rw [S.average_apply]
  have h := (innerSL ℂ u).integral_comp_comm (S.average_int r A f v)
  simp only [map_smul,smul_eq_mul] at h
  exact h.symm

theorem JointSpectrum.average_hermitian
    (ha : ContinuousLinearMap.adjoint A = A) (hf : ∀ t, conj (f t) = f t) (u v : H) :
    ⟪S.average r A f u,v⟫_ℂ = ⟪u,S.average r A f v⟫_ℂ := by
  rw [← inner_conj_symm,S.average_inner,S.average_inner,← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul,hf,inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,
    JointSpectrum.timeOrbit,S.transport_adjoint,ha]

#print axioms XuGap.JointSpectrum.timeOrbit_bound
#print axioms XuGap.JointSpectrum.timeOrbit_cont
#print axioms XuGap.JointSpectrum.average_int
#print axioms XuGap.JointSpectrum.weak_int
#print axioms XuGap.JointSpectrum.average_apply
#print axioms XuGap.JointSpectrum.average_bound
#print axioms XuGap.JointSpectrum.average_inner
#print axioms XuGap.JointSpectrum.average_hermitian

end XuGap
