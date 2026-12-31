import ChargeLimit.WordUnitary
import ChargeLimit.WordEvolution

/-! The Gram unitary intertwines the entire tube action. Its
definition only uses the dense finite sums. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def Flow.conjugate (K : Flow E) (U : E ≃ₗᵢ[ℂ] F) : Flow F where
  act z := U.conjStarAlgEquiv (K.act z)
  holomorphic :=
    U.toContinuousLinearEquiv.conjContinuousAlgEquiv.toContinuousLinearEquiv.differentiable.comp_differentiableOn
      K.holomorphic
  contract z hz := (NonUnitalStarAlgHom.norm_apply_le U.conjStarAlgEquiv _).trans (K.contract z hz)
  join z hz w hw := by rw [K.join _ hz _ hw,map_mul]

lemma Flow.conjugate_apply (K : Flow E) (U : E ≃ₗᵢ[ℂ] F) (z : Four) (v : E) :
    (K.conjugate U).act z (U v) = U (K.act z v) := by
  simp [conjugate]

namespace Evolution
variable {C B : Carrier G} (V : Evolution C S) (W : Evolution B S)

theorem shifted :
    Matches W.flow.spatial (V.flow.conjugate (C.unitary B)) := by
  intro t ht a
  exact ContinuousLinearMap.ext (congrFun
    (B.words.total.equalizer ((V.flow.conjugate (C.unitary B)).spatial t a).continuous
      (W.flow.spatial t a).continuous (funext fun x => by
        change (V.flow.conjugate (C.unitary B)).spatial t a (B.eval x) =
          W.flow.spatial t a (B.eval x)
        rw [W.action t ht,← C.unitary_eval B x,Flow.spatial,Flow.conjugate_apply]
        change C.unitary B (V.flow.spatial t a (C.eval x)) = _
        rw [V.action t ht,C.unitary_eval])))

theorem intertwine {z : Four} (hz : z ∈ future) (v : C.H) :
    C.unitary B (V.flow.act z v) = W.flow.act z (C.unitary B v) := by
  have he : Matches W.flow.spatial W.flow := fun _ _ _ => rfl
  rw [← V.flow.conjugate_apply (C.unitary B),(V.shifted W).unique he hz]

theorem vacua (v : C.H) : C.unitary B v ∈ W.flow.fixed ↔ v ∈ V.flow.fixed := by
  rw [Flow.fixed_iff,Flow.fixed_iff,← V.intertwine W (tick_future one_pos),
    (C.unitary B).injective.eq_iff]

end Evolution
end ChargeLimit.Heat
