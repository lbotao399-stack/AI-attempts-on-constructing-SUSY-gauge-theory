import XuGap.AngularTests

/-!
# Finite families of separated probes and stability under varying smearing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {I E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {l : Filter α}

/-- Choose a family once for the whole truncation. The kernels of
the tests are measured in the quotient by the null fields. -/
theorem Separated.finite_probes (P : Separated I E) :
    ∃ s : Finset I, Function.Injective
      (LinearMap.pi fun i : s => P.eval i : E →ₗ[ℂ] s → ℂ) := by
  let U (s : Finset I) := LinearMap.ker (LinearMap.pi fun i : s => P.eval i)
  have ex : ∃ n, ∃ s, Module.finrank ℂ (U s) = n :=
    ⟨_, ∅, rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec ex
  refine ⟨s, ?_⟩
  intro x y hxy
  apply P.detects
  intro i
  have sub : U (insert i s) ≤ U s := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    funext j
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨j, Finset.mem_insert_of_mem j.property⟩
  have eq : U (insert i s) = U s := Submodule.eq_of_le_of_finrank_le sub
    (hs.trans_le (Nat.find_min' ex ⟨insert i s,rfl⟩))
  have hm : x - y ∈ U (insert i s) := by
    rw [eq]
    exact LinearMap.mem_ker.mpr (by rw [map_sub,hxy,sub_self])
  have hv : P.eval i (x - y) = 0 :=
    congrFun (LinearMap.mem_ker.mp hm) ⟨i, Finset.mem_insert_self i s⟩
  exact sub_eq_zero.mp ((map_sub _ x y).symm.trans hv)

theorem tendsto_finite_reading [FiniteDimensional ℂ F]
    {T : α → E →L[ℂ] F} {A : E →L[ℂ] F}
    (h : ∀ x, Tendsto (fun r => T r x) l (𝓝 (A x))) :
    Tendsto T l (𝓝 A) := by
  let b := Module.finBasis ℂ E
  let R := (LinearMap.toContinuousLinearMap :
    (E →ₗ[ℂ] F) ≃ₗ[ℂ] (E →L[ℂ] F)).toLinearMap.comp
      (b.constr ℂ (M' := F)).toLinearMap
  have eq (f : E →L[ℂ] F) : R (fun i => f (b i)) = f := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact b.constr_basis ℂ _ i
  have lim : Tendsto (fun r i => T r (b i)) l (𝓝 (fun i => A (b i))) :=
    tendsto_pi_nhds.mpr (fun i => h _)
  have he := (R.continuous_of_finiteDimensional.tendsto _).comp lim
  simpa only [Function.comp_def,eq] using he

/-- Absorb the change in the tests before taking the limit.
The coefficient x is not assumed bounded. -/
theorem moving_reading_bound {T : α → E →L[ℂ] F} {A : E →L[ℂ] F}
    (inj : Function.Injective A) (h : Tendsto T l (𝓝 A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in l, ∀ x, ‖x‖ ≤ C * ‖T r x‖ := by
  obtain ⟨K,hk,b⟩ := A.toLinearMap.injective_iff_antilipschitz.mp inj
  have pos : 0 < (K : ℝ) := hk
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul (K : ℝ)
  rw [mul_zero] at hn
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [hn.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hr
  intro x
  have a : ‖x‖ ≤ (K : ℝ) * ‖A x‖ := by
    simpa only [dist_eq_norm, map_zero, sub_zero] using b.le_mul_dist x 0
  have a' : ‖A x‖ ≤ ‖T r x‖ + ‖T r - A‖ * ‖x‖ := by
    calc
      _ = ‖T r x - (T r - A) x‖ := by rw [ContinuousLinearMap.sub_apply,sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl ((T r - A).le_opNorm x))
  have z := a.trans (mul_le_mul_of_nonneg_left a' pos.le)
  have y := mul_le_mul_of_nonneg_right (le_of_lt hr) (norm_nonneg x)
  linarith

#print axioms XuGap.Separated.finite_probes
#print axioms XuGap.tendsto_finite_reading
#print axioms XuGap.moving_reading_bound

end XuGap
