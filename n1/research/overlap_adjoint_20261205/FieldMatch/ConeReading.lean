import ConeEstimate

/-! # Finite angular readings without rate assumptions -/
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


set_option maxHeartbeats 400000
open Metric

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {a p : ℝ → G} {f : ℝ → ℂ} {h : ℝ} {r : ℝ → ℝ}
    {L D : ℝ → G →L[ℂ] ℂ}

variable {E : Type} [AddCommGroup E] [Module ℂ E]

theorem cone_reading {S₀ : E →ₗ[ℂ] ℝ → G}
    (p : ∀ x, ContinuousOn (S₀ x) (Icc 0 1))
    (l : ContinuousOn L (Icc 0 1)) (d : ContinuousOn D (Icc 0 1))
    (hh : h ∈ Ioc (0:ℝ) 1) :
    ∃ m : Module.Dual ℂ E, ∀ x, m x =
      cone_mean h (fun s => L s (S₀ x s)) (fun s => D s (S₀ x s)) := by
  let F := fun x : E => cone_test h (fun s => L s (S₀ x s)) (fun s => D s (S₀ x s))
  have e (x : E) : IntervalIntegrable (F x) volume 0 h := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hh.2
    exact cone_continuous_test hh.1 ((l.clm_apply (p x)).mono sub)
      ((d.clm_apply (p x)).mono sub)
  let m : Module.Dual ℂ E := {
    toFun x := ((h:ℂ)^5)⁻¹ * ∫ s in (0:ℝ)..h, F x s
    map_add' x y := by
      have k : F (x+y) = fun s => F x s + F y s := by
        funext s
        simp only [F,cone_test,map_add,Pi.add_apply]
        ring
      rw [k,intervalIntegral.integral_add (e x) (e y),mul_add]
    map_smul' z x := by
      have k : F (z • x) = fun s => z * F x s := by
        funext s
        simp only [F,cone_test,map_smul,Pi.smul_apply,smul_eq_mul]
        ring
      rw [k,intervalIntegral.integral_const_mul,RingHom.id_apply,smul_eq_mul]
      ring }
  exact ⟨m,fun _ => rfl⟩

theorem cone_reading_limit [FiniteDimensional ℂ E]
    (S₀ : E →ₗ[ℂ] ℝ → G) (p : ∀ x, ContinuousOn (S₀ x) (Icc 0 1))
    (l : ContinuousOn L (Icc 0 1)) (d : ContinuousOn D (Icc 0 1))
    (v : ℕ → E) (q : ℕ → ℂ)
    (ha : ∀ h ∈ Ioc (0:ℝ) 1,
      Tendsto (fun n => q n - cone_mean h (fun s => L s (S₀ (v n) s))
        (fun s => D s (S₀ (v n) s))) atTop (𝓝 0)) :
    Tendsto (fun n => q n - L 0 (S₀ (v n) 0)) atTop (𝓝 0) := by
  choose m hm using fun i => cone_reading p l d (meridian_lengths.2 i)
  let k := (L 0).toLinearMap.comp ((LinearMap.proj (0:ℝ)).comp S₀)
  have h (x : E) : Tendsto (fun i => m i x) atTop (𝓝 (k x)) := by
    simp_rw [hm]
    exact (cone_limit (l.clm_apply (p x)) (d.clm_apply (p x))).comp meridian_lengths.1
  have t : ∀ i, Tendsto (fun r : ℝ => q ⌊r⌋₊ - m i (v ⌊r⌋₊)) atTop (𝓝 0) := by
    intro i
    simp_rw [hm]
    exact (ha _ (meridian_lengths.2 i)).comp tendsto_nat_floor_atTop
  have b := fixed_mean_limit m k h (fun r => v ⌊r⌋₊) (fun r => q ⌊r⌋₊) t
  simpa only [Function.comp_def,Nat.floor_natCast] using b.comp tendsto_natCast_atTop_atTop

theorem cone_price (l : ContinuousOn L (Icc 0 1)) (d : ContinuousOn D (Icc 0 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc (0:ℝ) 1, 5 * ‖L s‖ + ‖D s‖ ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const.mul l.norm).add d.norm :
      ContinuousOn (fun s => 5 * ‖L s‖ + ‖D s‖) (Icc (0:ℝ) 1))
  refine ⟨K,(norm_nonneg _).trans (hK 0 ⟨le_rfl,zero_le_one⟩),?_⟩
  intro s hs
  exact (le_abs_self _).trans (hK _ hs)

#print axioms XuGap.EnergyUnits.cone_reading
#print axioms XuGap.EnergyUnits.cone_reading_limit
#print axioms XuGap.EnergyUnits.cone_price

end EnergyUnits
end XuGap
