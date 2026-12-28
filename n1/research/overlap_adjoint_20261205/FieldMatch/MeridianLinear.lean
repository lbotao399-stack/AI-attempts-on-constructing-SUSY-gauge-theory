import MeridianLimit

/-! # Linear tests at every short meridian length -/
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


open Metric

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {h : ℝ}

/-- Only the chart on continuous sphere tests needs to be linear. -/
theorem meridian_functional (W : Submodule ℂ X) (L M : ℝ → Module.Dual ℂ W)
    (u : ∀ x, ContinuousOn (fun s => L s x) (Icc 0 1))
    (v : ∀ x, ContinuousOn (fun s => M s x) (Icc 0 1)) (hh : h ∈ Ioc 0 1) :
    ∃ f : Module.Dual ℂ X, ∀ x : W, f x =
      meridian_mean h (fun s => L s x) (fun s => M s x) := by
  let g := fun x : W => meridian_test h (fun s => L s x) (fun s => M s x)
  have sub : Icc (0:ℝ) h ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hh.2
  have p (x : W) : IntervalIntegrable (g x) volume 0 h :=
    meridian_integrable ((u x).mono sub |>.intervalIntegrable_of_Icc hh.1.le)
      ((v x).mono sub |>.intervalIntegrable_of_Icc hh.1.le)
  let k : Module.Dual ℂ W := {
    toFun x := (h:ℂ)⁻¹ * ∫ s in (0:ℝ)..h, g x s
    map_add' x y := by
      have e : g (x+y) = fun s => g x s + g y s := by
        funext s
        simp only [g,meridian_test,map_add,mul_add]
        abel
      rw [e,intervalIntegral.integral_add (p x) (p y),mul_add]
    map_smul' z x := by
      have e : g (z • x) = fun s => z * g x s := by
        funext s
        simp only [g,meridian_test,map_smul,smul_eq_mul]
        ring
      rw [e,intervalIntegral.integral_const_mul,RingHom.id_apply,smul_eq_mul]
      ring }
  obtain ⟨f,hf⟩ := LinearMap.exists_extend k
  exact ⟨f,fun x => DFunLike.congr_fun hf x⟩

def sphere_tests (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] :
    Submodule ℂ (Momentum → G) where
  carrier := {x | ContinuousOn x (sphere (0:Momentum) 1)}
  zero_mem' := continuousOn_const
  add_mem' := by intro x y u v; exact ContinuousOn.add u v
  smul_mem' := by intro r x u; exact continuousOn_const.smul u

theorem meridian_lengths :
    Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝[>] 0) ∧
    ∀ n : ℕ, 1 / ((n:ℝ)+1) ∈ Ioc (0:ℝ) 1 := by
  refine ⟨tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => ?_⟩,fun n => ?_⟩
  · exact Set.mem_Ioi.mpr (by positivity)
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by simp)⟩

#print axioms XuGap.EnergyUnits.meridian_functional
#print axioms XuGap.EnergyUnits.meridian_lengths

end EnergyUnits
end XuGap
