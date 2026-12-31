import ChargeLimit.WordGram

/-! Canonical unitary between any two Hilbert realizations of
the same finite Gram form, including its radical. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

namespace Carrier
variable (C F : Carrier G)

theorem isometry_exists : ∃ U : C.H →ₗᵢ[ℂ] F.H, ∀ x, U (C.eval x) = F.eval x := by
  obtain ⟨L,hL⟩ := C.words.extend F.eval (C:=1) fun x => by
    rw [one_mul,C.length,F.length]
  have hn (v : C.H) : ‖L v‖ = ‖v‖ := by
    refine C.words.total.induction_on v (isClosed_eq L.continuous.norm continuous_norm) ?_
    intro x
    rw [hL,F.length,C.length]
  exact ⟨⟨L.toLinearMap,hn⟩,hL⟩

theorem unitary_exists : ∃ U : C.H ≃ₗᵢ[ℂ] F.H, ∀ x, U (C.eval x) = F.eval x := by
  obtain ⟨U,hU⟩ := C.isometry_exists F
  have ho : Function.Surjective U := by
    intro v
    change v ∈ Set.range U
    refine F.words.total.induction_on v U.isometry.isClosedEmbedding.isClosed_range ?_
    exact fun x => ⟨C.eval x,hU x⟩
  exact ⟨LinearIsometryEquiv.ofSurjective U ho,hU⟩

def unitary : C.H ≃ₗᵢ[ℂ] F.H := (C.unitary_exists F).choose

theorem unitary_eval (x : D) : C.unitary F (C.eval x) = F.eval x :=
  (C.unitary_exists F).choose_spec x

theorem unitary_unique {U : C.H ≃ₗᵢ[ℂ] F.H} (h : ∀ x, U (C.eval x) = F.eval x) :
    U = C.unitary F := by
  ext v
  exact congrFun (C.words.total.equalizer U.continuous (C.unitary F).continuous
    (funext fun x => (h x).trans (C.unitary_eval F x).symm)) v

end Carrier
end ChargeLimit.Heat
