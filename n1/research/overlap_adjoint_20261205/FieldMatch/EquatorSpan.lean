import TraceDiagonal

/-! # Fixed means and unrestricted radial coefficients in finite dimension -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {ι : Type} {l : Filter ι} [l.NeBot]

theorem finite_functional_span (f : ι → Module.Dual ℂ E) (g : Module.Dual ℂ E)
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    g ∈ Submodule.span ℂ (Set.range f) := by
  let W := Submodule.span ℂ (Set.range f)
  change g ∈ W
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)]
  rw [Submodule.mem_dualAnnihilator]
  intro x hx
  have e (i : ι) : f i x = 0 :=
    (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have k : Tendsto (fun i => f i x) l (𝓝 (0:ℂ)) := by
    simp_rw [e]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (h x) k

theorem finite_functional_limit (f : ι → Module.Dual ℂ E) (g : Module.Dual ℂ E)
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) (u : ℝ → E)
    (b : ∀ i, Tendsto (fun t => f i (u t)) atTop (𝓝 0)) :
    Tendsto (fun t => g (u t)) atTop (𝓝 0) := by
  let W : Submodule ℂ (Module.Dual ℂ E) := {
    carrier := {L | Tendsto (fun t => L (u t)) atTop (𝓝 0)}
    zero_mem' := tendsto_const_nhds
    add_mem' := by
      intro x y hx hy
      change Tendsto (fun t => x (u t)) atTop (𝓝 0) at hx
      change Tendsto (fun t => y (u t)) atTop (𝓝 0) at hy
      change Tendsto (fun t => (x+y) (u t)) atTop (𝓝 0)
      simpa only [LinearMap.add_apply,add_zero] using hx.add hy
    smul_mem' := by
      intro c x hx
      change Tendsto (fun t => x (u t)) atTop (𝓝 0) at hx
      change Tendsto (fun t => (c • x) (u t)) atTop (𝓝 0)
      simpa only [LinearMap.smul_apply,smul_zero] using hx.const_smul c }
  have k : Submodule.span ℂ (Set.range f) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact b i)
  exact k (finite_functional_span f g h)

theorem fixed_mean_limit (f : ι → Module.Dual ℂ E) (g : Module.Dual ℂ E)
    (h : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) (u : ℝ → E) (v : ℝ → ℂ)
    (b : ∀ i, Tendsto (fun t => v t - f i (u t)) atTop (𝓝 0)) :
    Tendsto (fun t => v t - g (u t)) atTop (𝓝 0) := by
  let F : Module.Dual ℂ E → Module.Dual ℂ (ℂ × E) :=
    fun p => LinearMap.fst ℂ ℂ E - p.comp (LinearMap.snd ℂ ℂ E)
  exact finite_functional_limit (fun i => F (f i)) (F g)
    (fun x => tendsto_const_nhds.sub (h x.2)) (fun t => (v t,u t)) b

#print axioms XuGap.EnergyUnits.finite_functional_span
#print axioms XuGap.EnergyUnits.finite_functional_limit
#print axioms XuGap.EnergyUnits.fixed_mean_limit

end EnergyUnits
end XuGap
