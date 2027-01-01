import ChargeLimit.ResponseFluctuation

/-! The second coefficient exists at every positive beta. Taking it first recovers the same low-temperature limit. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

variable {P : ℝ → GaugeField N}

theorem small_field (hc : IsCutoff c) (hr : D.Represents P κ) (hP : Tendsto P (𝓝 0) (𝓝 1))
    (hb : 0 < β) :
    Tendsto (fun t => rate β c (P t) / t^2) (𝓝[≠] 0) (𝓝 (4 * (κ - D.coefficient β 0))) := by
  apply (((D.at_zero hc hb).const_sub κ).const_mul 4).congr'
  have h := (hP.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))).eventually (Laplace.near_one hc N)
  filter_upwards [h,self_mem_nhdsWithin] with t he ht
  exact (D.convert_rate hc hr hb (show t ≠ 0 from ht) he.1).symm

theorem reversed (hc : IsCutoff c) (hr : D.Represents P κ) (hP : Tendsto P (𝓝 0) (𝓝 1)) :
    Tendsto (fun β => limUnder (𝓝[≠] 0) (fun t => rate β c (P t) / t^2)) atTop (𝓝 (4 * κ)) := by
  have ht := ((D.coefficient_limit hc).const_sub κ).const_mul 4
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact (D.small_field hc hr hP hb).limUnder_eq.symm

theorem agree {A : Tree.Links N} (hc : IsCutoff c) (hr : D.Represents P (Tree.effective A/16))
    (hP : Tree.Tangent P A) :
    Tendsto (fun p : ℝ × ℝ => rate p.1 c (P p.2) / p.2^2) punctured (𝓝 (Tree.effective A/4)) ∧
    Tendsto (fun β => limUnder (𝓝[≠] 0) (fun t => rate β c (P t) / t^2))
      atTop (𝓝 (Tree.effective A/4)) ∧
    Tendsto (fun t => limUnder atTop (fun β => rate β c (P t) / t^2))
      (𝓝[≠] 0) (𝓝 (Tree.effective A/4)) := by
  have h := Laplace.tendsto_cold hP
  have he : 4*(Tree.effective A/16) = Tree.effective A/4 := by ring
  exact ⟨he ▸ D.joint hc hr h,he ▸ D.reversed hc hr h,Laplace.ordered hc hP⟩

end Expansion

end ChargeLimit.Thermal
