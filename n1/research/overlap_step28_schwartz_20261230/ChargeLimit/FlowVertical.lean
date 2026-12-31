import ChargeLimit.FlowEdge

/-! Holomorphic boundary uniqueness on the time axis makes heat
part of the translation bicommutant for every admissible extension. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

variable {K L : Flow E} {t : ℝ}

omit [CompleteSpace E] in
lemma vertical_unique {f g : ℂ → E} (hf : DifferentiableOn ℂ f Glue.upper)
    (hg : DifferentiableOn ℂ g Glue.upper)
    (h : ∀ a : ℂ, a.im = 0 → ∃ x, Tendsto f (𝓝[Glue.upper] a) (𝓝 x) ∧
      Tendsto g (𝓝[Glue.upper] a) (𝓝 x)) (ht : 0 < t) : f (t*I) = g (t*I) := by
  apply sub_eq_zero.mp
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right]
  have hd : DifferentiableOn ℂ (fun w => ⟪y,f w - g w⟫_ℂ) Glue.upper :=
    (innerSL ℂ y).differentiable.comp_differentiableOn (hf.sub hg)
  refine Glue.boundary_zero hd ?_ (show 0 < ((t:ℂ)*I).im by simpa)
  intro a ha
  obtain ⟨x,hu,hv⟩ := h a ha
  have he := (tendsto_const_nhds (x:=y)).inner (𝕜:=ℂ) (hu.sub hv)
  rw [sub_self,inner_zero_right] at he
  exact he

lemma Flow.vertical (K : Flow E) (v : E) :
    DifferentiableOn ℂ (fun s => K.act (timeLine s) v) Glue.upper :=
  (ContinuousLinearMap.apply ℂ E v).differentiable.comp_differentiableOn
    (K.holomorphic.comp timeLine_holomorphic.differentiableOn (fun _ hz => timeLine_future hz))

lemma timeLine_tick (t : ℝ) : timeLine (t * I) = tick t := by
  simp [timeLine_front,Physical.atTime]

namespace Realizes
variable (h : Realizes R K)
include h

theorem tick_eq (h' : Realizes R L) (ht : 0 < t) : K.act (tick t) = L.act (tick t) := by
  ext v
  rw [← timeLine_tick]
  exact vertical_unique (K.vertical v) (L.vertical v)
    (fun _ ha => ⟨_,h.axis ha v,h'.axis ha v⟩) ht

lemma member (ht : 0 < t) : K.act (tick t) ∈ R.algebra := by
  apply R.mem_algebra.mpr
  intro b hb
  ext v
  rw [← timeLine_tick]
  refine vertical_unique (b.differentiable.comp_differentiableOn (K.vertical v))
    (K.vertical (b v)) ?_ ht
  intro a ha
  have he (x : X) : R.U x (b v) = b (R.U x v) :=
    DFunLike.congr_fun (R.mem_commutant.mp hb x) v
  have hh := h.axis ha (b v)
  rw [he] at hh
  exact ⟨_,(b.continuous.tendsto _).comp (h.axis ha v),hh⟩

def heat (h : Realizes R K) (ht : 0 < t) : R.algebra := ⟨K.act (tick t),h.member ht⟩

theorem front_eq (h' : Realizes R L) (ht : 0 < t) (x : X) :
    K.move t x = L.move t x := by rw [h.front ht,h'.front ht,h.tick_eq h' ht]

end Realizes
end ChargeLimit.Heat
