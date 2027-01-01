import TargetReconstruction.OneLattice.AssemblyA
import SchwartzKernel.Kernel

namespace TargetReconstruction.OneLattice.Assembly
open MeasureTheory Filter Paper SchwartzKernel
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} {k : ℕ} {v : Fin k → V}
  {χ : Fin k → Test} {H : (Fin k → Space) → ℂ}

theorem integrableWeight (hc : ∀ i, HasCompactSupport (χ i)) (h : Decreasing (word v χ))
    (hH : ContinuousOn H {y | Function.Injective y}) : Integrable (fun x => weight χ x * H x) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := box χ)
    (fun _ hx => inBox (left_ne_zero_of_mul hx))).mp ?_
  refine ((smoothWeight χ).continuous.continuousOn.mul (hH.mono ?_)).integrableOn_compact (compactBox hc)
  intro x hx
  have hm := Set.mem_univ_pi.mp hx
  have lt (i j : Fin k) (hij : i < j) : x j 3 < x i 3 :=
    List.pairwise_ofFn.mp h.2 hij _ (hm i) _ (hm j)
  intro i j he
  exact le_antisymm (le_of_not_gt fun hij => (lt j i hij).ne (congrArg (· 3) he))
    (le_of_not_gt fun hij => (lt i j hij).ne (congrArg (· 3) he.symm))

theorem integrableTest (h : Integrable H) (P : Joint k) : Integrable (fun x => H x * P x) :=
  h.mul_bdd P.continuous.aestronglyMeasurable (.of_forall (norm_le_sn 0 P))

/-- Pairing with an integrable kernel is bounded by the zeroth seminorm. -/
def integralForm (h : Integrable H) : Joint k →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun P => ∫ x, H x * P x)
    (fun P Q => by
      simp only [add_apply, mul_add]
      exact integral_add (integrableTest h P) (integrableTest h Q))
    (fun z P => by
      simp only [smul_apply, RingHom.id_apply, smul_eq_mul, ← integral_const_mul, mul_left_comm (H _) z])
    (by
      refine ⟨Finset.Iic (0, 0), ∫ x, ‖H x‖, integral_nonneg fun _ => norm_nonneg _, fun P => ?_⟩
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (h.norm.mul_const _) (.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_sn 0 P x) (norm_nonneg _))

variable [AddCommGroup V] [Module ℂ V]

theorem value_product (G : Points V) (h : Integrable (fun x => weight χ x * G k x v))
    {g : Fin k → Test} {P : Joint k} (hP : IsProduct g P) :
    value G (word v (factors χ g)) = integralForm h P := by
  rw [word, Periodic.Point.value_fn]
  change _ = ∫ x, weight χ x * G k x v * P x
  exact integral_congr_ae (.of_forall fun x => by
    simp only [weight, factors_apply, Finset.prod_mul_distrib, hP x, mul_right_comm])

theorem timed_unit (j : (Field → ℂ) →ₗ[ℂ] V) (l : Field) :
    timed j (unit l) = timeFactor l • j (unit l) := by
  rw [← map_smul]
  apply congrArg j
  ext i
  by_cases hi : i = l <;> simp [unit, hi]

/-- Pull all time factors out of the multilinear form. -/
theorem timed_value (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (l : Fin k → Field) (x : Fin k → Space) :
    (G k x fun i => timed j (unit (l i))) = (∏ i, timeFactor (l i)) * G k x fun i => j (unit (l i)) := by
  simp only [timed_unit, MultilinearMap.map_smul_univ, smul_eq_mul]

/-- Take both limits on products and identify the second limit by density. -/
theorem twoLimits (lim : LimitNode) (A : ℕ → ℕ → Joint k →L[ℂ] ℂ)
    (B : ℕ → (Fin k → Test) → ℂ) (I : Joint k →L[ℂ] ℂ)
    (hA : ∀ᶠ m in atTop, ∀ g P, IsProduct g P → Tendsto (fun n => A m n P) atTop (𝓝 (B m g)))
    (hB : ∀ g P, IsProduct g P → Tendsto (fun m => B m g) atTop (𝓝 (I P))) :
    ∃ T : ℕ → Joint k →L[ℂ] ℂ, (∀ᶠ m in atTop, ∀ P, Tendsto (fun n => A m n P) atTop (𝓝 (T m P))) ∧
      ∀ P, Tendsto (fun m => T m P) atTop (𝓝 (I P)) := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hA
  choose! T hT using fun m (hm : m₀ ≤ m) => lim k (A m) fun g P hP => ⟨_, hm₀ m hm g P hP⟩
  have prod (g : Fin k → Test) (P : Joint k) (hP : IsProduct g P) :
      Tendsto (fun m => T m P) atTop (𝓝 (I P)) := by
    apply (hB g P hP).congr'
    filter_upwards [eventually_ge_atTop m₀] with m hm
    exact tendsto_nhds_unique (hm₀ m hm g P hP) (hT m hm P)
  obtain ⟨L, hL⟩ := lim k T fun g P hP => ⟨_, prod g P hP⟩
  have eq : L = I := by
    apply ContinuousLinearMap.ext_on (products_dense Space k)
    rintro P ⟨g, -, hP⟩
    exact tendsto_nhds_unique (hL P) (prod g P hP)
  exact ⟨T, eventually_atTop.mpr ⟨m₀, hT⟩, eq ▸ hL⟩

end
end TargetReconstruction.OneLattice.Assembly
