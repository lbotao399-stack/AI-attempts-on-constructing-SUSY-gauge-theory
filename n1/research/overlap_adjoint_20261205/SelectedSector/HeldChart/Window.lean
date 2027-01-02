import HeldChart.ScalarMeasure

/-! A single neighborhood works simultaneously for all protected inputs. There is no compact-support requirement on the unheld Gaussian coordinates. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

variable [DecidableEq J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset J) (u : E) (U : E → J → SU2) (a : E → J → Fin 3 → ℝ) (g : ℝ)
    {S : Set (ι → ℝ)}

theorem margins :
    ∃ P ∈ 𝓝 (0 : Fin 3 → ℝ), ∃ Q ∈ 𝓝 (1 : SU2),
      ∀ x ∈ P, ∀ V ∈ Q, protectedPair x V ∧ admissible x := by
  obtain ⟨p,hp,q,hq,h⟩ := mem_nhds_prod_iff.mp joint_protection
  refine ⟨p ∩ {x | admissible x},inter_mem hp admissible_near,q,hq,?_⟩
  exact fun x hx V hV => ⟨h (a := (x,V)) ⟨hx.1,hV⟩,hx.2⟩

def window := margins.choose

theorem window_nhds : window ∈ 𝓝 (0 : Fin 3 → ℝ) := margins.choose_spec.1

theorem safe {x : Fin 3 → ℝ} (h : x ∈ window) : admissible x := by
  obtain ⟨Q,hQ,e⟩ := margins.choose_spec.2
  exact (e x h 1 (mem_of_mem_nhds hQ)).2

def relative (w : E) (i : J) := U u i * (U w i)⁻¹

def domain (S : Set (ι → ℝ)) := ∀ z ∈ S, ∀ i ∈ s, a u i + g • blocks coord z i ∈ window

def moving (w : E) := change coord (row s g (a u) (a w) (relative u U w))

variable (hc : ∀ i, ContinuousAt (fun w => U w i) u)
    (bound : domain coord s u a g S)

omit [Fintype J] [DecidableEq J] [NormedSpace ℝ E] in
include hc bound in
theorem simultaneous :
    ∀ᶠ w in 𝓝 u, ∀ z ∈ S, active coord s g (a u) (relative u U w) z := by
  obtain ⟨Q,hQ,e⟩ := margins.choose_spec.2
  have h : ∀ᶠ w in 𝓝 u, ∀ i ∈ s, relative u U w i ∈ Q := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro i _
    have t : Tendsto (fun w => relative u U w i) (𝓝 u) (𝓝 1) := by
      have t₀ : ContinuousAt (fun w => U u i * (U w i)⁻¹) u :=
        continuousAt_const.mul (hc i).inv
      simpa only [ContinuousAt,mul_inv_cancel,relative] using t₀
    exact t hQ
  filter_upwards [h] with w hw z hz i hi
  exact (e _ (bound z hz i hi) _ (hw i hi)).1

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.margins
#print axioms XuGap.HeldChart.window
#print axioms XuGap.HeldChart.window_nhds
#print axioms XuGap.HeldChart.safe
#print axioms XuGap.HeldChart.relative
#print axioms XuGap.HeldChart.domain
#print axioms XuGap.HeldChart.moving
#print axioms XuGap.HeldChart.simultaneous
