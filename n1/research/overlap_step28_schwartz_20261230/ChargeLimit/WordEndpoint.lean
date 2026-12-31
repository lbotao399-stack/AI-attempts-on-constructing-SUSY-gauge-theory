import ChargeLimit.WordEvolution

/-! Two real Gram entries characterize a normalized invariant word.
No dimension assumption is made about the invariant subspace. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

def VacuumPair (G : Entries D) (S : ℝ → Three → D → D) (o : D) :=
  (G o o).re = 1 ∧ (G o (S 1 0 o)).re = 1

namespace Evolution
variable {C : Carrier G} (V : Evolution C S) {o : D}

theorem clock (o : D) : V.flow.act (tick 1) (C.eval o) = C.eval (S 1 0 o) := by
  simpa [Flow.spatial] using V.action 1 one_pos 0 o

theorem fixed_iff (o : D) :
    C.eval o ∈ V.flow.fixed ↔ (G o (S 1 0 o)).re = (G o o).re := by
  rw [Flow.fixed_iff,V.clock]
  constructor
  · intro he
    rw [← C.form,← C.form,he]
  intro hv
  have hn := V.contraction one_pos 0 o
  rw [← C.length,← C.length] at hn
  have hh : ‖C.eval o - C.eval (S 1 0 o)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜:=ℂ),C.form,RCLike.re_to_complex,hv,C.square]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))).symm

theorem vacuum_iff : VacuumPair G S o ↔ C.eval o ∈ V.flow.fixed ∧ ‖C.eval o‖ = 1 := by
  rw [V.fixed_iff]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hy.trans hx.symm,by rw [C.length,wordNorm,hx,Real.sqrt_one]⟩
  rintro ⟨he,hu⟩
  have hx := C.square o
  rw [hu,one_pow] at hx
  exact ⟨hx,he.trans hx⟩

def endpoint (h : VacuumPair G S o) : UnitEnd V.flow :=
  ⟨C.eval o,(V.vacuum_iff.mp h).1,(V.vacuum_iff.mp h).2⟩

end Evolution
end ChargeLimit.Heat
