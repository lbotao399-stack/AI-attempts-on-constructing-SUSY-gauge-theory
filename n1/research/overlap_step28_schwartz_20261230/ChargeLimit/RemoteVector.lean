import ChargeLimit.RemoteProfile

/-! Exact averaging identity for the frequency multiplier. The test
averaging the spacetime translations has integral one. We only use
weak integration against continuous linear functionals to obtain the
vector equality. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology InnerProductSpace FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered Spectral
variable {T : QuantumTheory} (W : IsWightman T)

lemma stretch_dual (n : ℕ) (p a : X) :
    ⟪p,stretch n a⟫_ℝ = ⟪a,stretch n p⟫_ℝ := by
  rw [stretch_apply,stretch_apply,real_inner_smul_right,real_inner_smul_right,real_inner_comm]

lemma shifted_transform (u : Test) (a : X) :
    𝓕 (modulate u a) = shiftBy a (𝓕 u) := by
  ext x
  exact transform_modulate u a x

theorem remote_vector (n : ℕ) (u : Test) :
    applied W (𝓕 (remote n u)) =
      (translations (base W)).average remoteTest n (applied W (𝓕 u)) := by
  let R := translations (base W)
  apply ext_inner_left ℂ
  intro v
  let F := (innerSL ℂ v).comp ((applied W).comp (fourierCLM ℂ Test))
  have hi := (integrate_waves F u remoteTest (stretch n) (stretch n) (stretch_dual n)).2
  rw [remoteTest,fourierInv_fourier_eq] at hi
  change F (multiplier (stretch n) remoteWave u) =
    (innerSL ℂ v) (R.average remoteTest n (applied W (𝓕 u)))
  rw [← hi,Rep.average_eq]
  have hc := (innerSL ℂ v).integral_comp_comm
    ((R.widen n).integrable remoteTest (applied W (𝓕 u)))
  refine Eq.trans ?_ hc
  apply integral_congr_ae
  filter_upwards with a
  rw [map_smul,smul_eq_mul]
  have he : applied W (𝓕 (modulate u (stretch n a))) =
      (R.widen n).U a (applied W (𝓕 u)) := by
    rw [shifted_transform,applied_translate]
    rfl
  exact congrArg (fun x => remoteTest a * innerSL ℂ v x) he

lemma pair_norm (f : Test) :
    vacuumNumber (kin W) (pairWord f) = (‖applied W f‖^2:ℂ) := by
  have he := field_adj (kin W) (.bilinear false) (mirror f)
  rw [bilinear_dagger,Bool.not_false,mirror_twice] at he
  let Ω := vacuum (kin W)
  refine (he Ω (T.field (.bilinear true) f Ω)).symm.trans ?_
  change ⟪applied W f,applied W f⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K]
  rfl

end ChargeLimit.Tubes
