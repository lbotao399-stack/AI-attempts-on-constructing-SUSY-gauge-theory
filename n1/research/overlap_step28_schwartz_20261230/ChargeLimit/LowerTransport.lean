import ChargeLimit.LowerTest
import ChargeLimit.WordTransport
import ChargeLimit.WordEndpoint

/-! Precise lower-family transfer. The dense Gram unitary carries
the whole tube, the invariant subspace and any marked vacuum. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
variable {D₀ : Type} [AddCommGroup D₀] [Module ℂ D₀]
    {G₀ : Entries D₀} {S₀ : ℝ → Three → D₀ → D₀} {j : D₀ → D}
variable {C₀ : Carrier G₀} {C : Carrier G}
namespace Generation
variable (h : Generation G₀ G j) (k : Compatible G S₀ S j)
    (V : Evolution C₀ S₀) (W : Evolution C S)

def unitary (h : Generation G₀ G j) (C₀ : Carrier G₀) (C : Carrier G) : C₀.H ≃ₗᵢ[ℂ] C.H :=
  C₀.unitary (h.carrier C)

lemma unitary_eval (x : D₀) : h.unitary C₀ C (C₀.eval x) = C.eval (j x) :=
  C₀.unitary_eval (h.carrier C) x

theorem unique {U : C₀.H ≃ₗᵢ[ℂ] C.H} (hu : ∀ x, U (C₀.eval x) = C.eval (j x)) :
    U = h.unitary C₀ C := C₀.unitary_unique (h.carrier C) hu

include k in
theorem intertwine {z : Four} (hz : z ∈ future) (v : C₀.H) :
    h.unitary C₀ C (V.flow.act z v) = W.flow.act z (h.unitary C₀ C v) :=
  V.intertwine (h.lower_evolution k W) hz v

include k in
theorem fixed (v : C₀.H) :
    h.unitary C₀ C v ∈ W.flow.fixed ↔ v ∈ V.flow.fixed :=
  V.vacua (h.lower_evolution k W) v

include h k V W in
theorem vacuum_iff {o : D₀} : VacuumPair G S (j o) ↔ VacuumPair G₀ S₀ o := by
  rw [W.vacuum_iff,V.vacuum_iff,← h.unitary_eval (C₀:=C₀),h.fixed k V W,
    (h.unitary C₀ C).norm_map]

theorem endpoint {o : D₀} (ho : VacuumPair G₀ S₀ o) (ho' : VacuumPair G S (j o)) :
    h.unitary C₀ C (V.endpoint ho).vec = (W.endpoint ho').vec :=
  h.unitary_eval o

end Generation
end ChargeLimit.Heat
