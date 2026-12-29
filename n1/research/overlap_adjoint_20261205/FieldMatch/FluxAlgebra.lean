import FluxGram

/-!
# Testing a full core identity on the local word matrix alone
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

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    {v : W →ₗ[ℂ] D} {A B : W →ₗ[ℂ] H}

variable (R : FluxReadings g e v) (h : wordGraph s v)

include h in
theorem ops_word {X Y : Ops D}
    (t : ∀ i j, ⟪v i,X.act (v j)⟫_ℂ = ⟪v i,Y.act (v j)⟫_ℂ) : X = Y := by
  have d (i : W) : X.dagger.act (v i) = Y.dagger.act (v i) := by
    apply Subtype.ext
    apply word_ext h
    intro j
    change ⟪X.dagger.act (v i),v j⟫_ℂ = ⟪Y.dagger.act (v i),v j⟫_ℂ
    rw [X.dagger.pair,Y.dagger.pair,X.involution,Y.involution,t]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply word_ext h
  intro i
  change ⟪X.act x,v i⟫_ℂ = ⟪Y.act x,v i⟫_ℂ
  rw [X.pair,Y.pair,d]

include h in
theorem word_ops {X Y : Ops D}
    (t : ∀ i j, ⟪X.act (v i),v j⟫_ℂ = ⟪Y.act (v i),v j⟫_ℂ) : X = Y := by
  apply ops_word h
  intro i j
  rw [← inner_conj_symm,t,inner_conj_symm]

def measuredQ (i : Fin 2) : Ops D :=
  fluxOp h (flux_norm R i).1 (flux_norm R i).2 (R.pair i) (flux_clock R i)

theorem measured_action (i : Fin 2) (u : W) :
    ((measuredQ R h i).act (v u) : H) = R.Q i u :=
  flux_value h _ _ _ _ u

theorem measured_reflection (i : Fin 2) (u : W) :
    ((measuredQ R h i).dagger.act (v u) : H) = R.bar i u :=
  flux_reflected h _ _ _ _ u

theorem measured_odd (i : Fin 2) :
    e.parityOp * measuredQ R h i + measuredQ R h i * e.parityOp = 0 := by
  apply word_ops h
  intro u w
  change ⟪e.parityOp.act ((measuredQ R h i).act (v u)) +
    (measuredQ R h i).act (e.parityOp.act (v u)),v w⟫_ℂ = ⟪(0:D),v w⟫_ℂ
  rw [inner_add_left,e.parityOp.pair,e.hermitian,inner_zero_left]
  rw [(measuredQ R h i).pair (e.parityOp.act (v u))]
  change ⟪((measuredQ R h i).act (v u):H), e.Γ (v w)⟫_ℂ +
    ⟪e.Γ (v u),((measuredQ R h i).dagger.act (v w):H)⟫_ℂ = 0
  rw [measured_action,measured_reflection,R.odd]

theorem measured_commutes (μ : Fin 4) (i : Fin 2) :
    Commute (g.π μ) (measuredQ R h i) := by
  apply word_ops h
  intro u w
  change ⟪(g.π μ).act ((measuredQ R h i).act (v u)),v w⟫_ℂ =
    ⟪(measuredQ R h i).act ((g.π μ).act (v u)),v w⟫_ℂ
  rw [(g.π μ).pair,g.hermitian,(measuredQ R h i).pair ((g.π μ).act (v u))]
  change ⟪((measuredQ R h i).act (v u):H), ((g.π μ).act (v w):H)⟫_ℂ =
    ⟪((g.π μ).act (v u):H),((measuredQ R h i).dagger.act (v w):H)⟫_ℂ
  rw [measured_action,measured_reflection,R.translate]

#print axioms XuGap.EnergyUnits.ops_word
#print axioms XuGap.EnergyUnits.word_ops
#print axioms XuGap.EnergyUnits.measured_action
#print axioms XuGap.EnergyUnits.measured_reflection
#print axioms XuGap.EnergyUnits.measured_odd
#print axioms XuGap.EnergyUnits.measured_commutes

end EnergyUnits
end XuGap
