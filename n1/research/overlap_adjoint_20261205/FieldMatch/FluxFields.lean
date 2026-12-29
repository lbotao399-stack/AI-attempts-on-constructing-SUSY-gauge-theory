import FluxWordCore

/-!
# Local field words on the original Hilbert space give the first energy graph core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

open Continuum (Tests Fields hookTests)

variable {S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {Λ : Type*} (F : Fields m t Λ)

def wordStates : (List (Λ × t.compact) →₀ ℂ) →ₗ[ℂ] D :=
  Finsupp.linearCombination ℂ (fun w => (F.word w).act s.Ω)

theorem word_single (w : List (Λ × t.compact)) :
    wordStates F (Finsupp.single w 1) = (F.word w).act s.Ω := by
  rw [wordStates,Finsupp.linearCombination_single,one_smul]

theorem word_range :
    LinearMap.range (D.subtype.comp (wordStates F)) =
      Submodule.span ℂ (range F.state) := by
  unfold wordStates
  rw [← Finsupp.linearCombination_linear_comp,Finsupp.range_linearCombination]
  rfl

theorem norm_energy_parts (s : Sector D) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (x : D) : ‖x‖ ≤ ‖(1+s.energy) x‖ ∧ ‖s.energy x‖ ≤ ‖(1+s.energy) x‖ := by
  have a : 0 ≤ RCLike.re ⟪x,s.energy x⟫_ℂ := pos x
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    rw [LinearMap.add_apply,Module.End.one_apply,norm_add_sq (𝕜 := ℂ)] <;>
      linarith [sq_nonneg ‖x‖,sq_nonneg ‖s.energy x‖]

theorem word_graph_of_fields (g : Generators m)
    (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re) (cyc : F.HilbertCyclic) :
    wordGraph s (wordStates F) := by
  intro x
  have a (n : ℕ) : ∃ p, ‖(1+s.energy) (x - wordStates F p)‖ < 1/((n:ℝ)+1) := by
    obtain ⟨w,hw,kw⟩ := F.energy_cyclic g pos cyc 1 x (1/((n:ℝ)+1)) (by positivity)
    rw [← word_range,LinearMap.mem_range] at hw
    obtain ⟨p,hp⟩ := hw
    rw [pow_one,← show wordStates F p = w from Subtype.ext hp] at kw
    exact ⟨p,kw⟩
  choose p hp using a
  refine ⟨p,?_ ,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn
    rw [dist_comm,dist_eq_norm,← Submodule.coe_sub,Submodule.norm_coe]
    exact ((norm_energy_parts s pos _).1.trans_lt (hp n)).trans hn
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn
  rw [dist_comm,dist_eq_norm,← Submodule.coe_sub,Submodule.norm_coe,← map_sub]
  exact ((norm_energy_parts s pos _).2.trans_lt (hp n)).trans hn

#print axioms XuGap.EnergyUnits.word_single
#print axioms XuGap.EnergyUnits.word_range
#print axioms XuGap.EnergyUnits.norm_energy_parts
#print axioms XuGap.EnergyUnits.word_graph_of_fields

end EnergyUnits
end XuGap
