import ChargeLimit.FlowHolomorphic

/-! Forward-spectrum translations give the entire holomorphic heat
action, its real fronts and the correct fixed subspace. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

namespace Forward
variable (hr : Forward R) {t : ℝ}

theorem norm (hz : z ∈ future) : ‖hr.element z‖ ≤ 1 := by
  refine character_norm zero_le_one fun φ => ?_
  rw [hr.element_val hz]
  by_cases hl : Live φ
  · rw [hl.signal_eq]
    simpa using heatSymbol_bound (hl.allowed hr) (rate_pos hz).le
  simp [silent hl]

theorem mul (hz : z ∈ future) {w : Four} (hw : w ∈ future) :
    hr.element (z+w) = hr.element z * hr.element w := by
  refine same_characters fun φ => ?_
  rw [map_mul,hr.element_val (future_add_mem hz hw),hr.element_val hz,hr.element_val hw]
  by_cases hl : Live φ
  · rw [hl.signal_eq,hl.signal_eq,hl.signal_eq]
    simp only [heatSymbol,oscillation_add,exp_add]
  simp [silent hl]

theorem translate (ht : 0 < t) (x : X) :
    hr.element (front t x) = R.unitary x * hr.element (tick t) := by
  refine same_characters fun φ => ?_
  rw [map_mul,hr.element_val (front_mem ht x),hr.element_val (tick_future ht)]
  by_cases hl : Live φ
  · rw [hl.signal_eq,hl.signal_eq,hl.wave x,heatSymbol,front,oscillation_add,
      oscillation_coord,exp_add,mul_comm]
    rfl
  simp [silent hl]

lemma star_tick (ht : 0 < t) : star (hr.element (tick t)) = hr.element (tick t) := by
  refine same_characters fun φ => ?_
  rw [map_star,hr.element_val (tick_future ht)]
  by_cases hl : Live φ
  · rw [hl.signal_eq,heatSymbol,oscillation_tick]
    rw [← ofReal_neg,← ofReal_exp,Complex.star_def,Complex.conj_ofReal]
  simp [silent hl]

theorem star_front (ht : 0 < t) (x : X) :
    star (hr.element (front t x)) = hr.element (front t (-x)) := by
  rw [hr.translate ht,hr.translate ht,star_mul,hr.star_tick ht,R.unitary_neg,mul_comm]

def flow (hr : Forward R) : Flow E where
  act z := (hr.element z).val
  holomorphic := R.algebra.toSubalgebra.toSubmodule.subtypeL.differentiable.comp_differentiableOn
    hr.analytic
  contract := fun _ hz => hr.norm hz
  join := fun _ hz _ hw => congrArg Subtype.val (hr.mul hz hw)

theorem move (ht : 0 < t) (x : X) :
    hr.flow.move t x = R.op x * hr.flow.act (tick t) :=
  congrArg Subtype.val (hr.translate ht x)

theorem reflected (ht : 0 < t) (x : X) :
    star (hr.flow.move t x) = hr.flow.move t (-x) :=
  congrArg Subtype.val (hr.star_front ht x)

theorem fixed_space : hr.flow.fixed = R.fixedSpace := by
  ext x
  constructor
  · intro hx a
    have hu := hr.flow.constant hx _ (front_mem (t:=1) one_pos a)
    change hr.flow.move 1 a x = x at hu
    rw [hr.move one_pos] at hu
    change R.op a (hr.flow.act (tick 1) x) = x at hu
    rwa [hr.flow.fixed_iff.mp hx,R.op_apply] at hu
  intro hx
  rw [Flow.fixed_iff]
  change (hr.element (tick 1)).val x = x
  rw [element,dif_pos (tick_future one_pos),hr.fixed _ hx]
  simp [heatSymbol,oscillation]

def endpoint (hr : Forward R) (x : E) (hx : x ∈ R.fixedSpace) (hu : ‖x‖ = 1) : UnitEnd hr.flow :=
  ⟨x,hr.fixed_space.symm ▸ hx,hu⟩

end Forward
end ChargeLimit.Heat
