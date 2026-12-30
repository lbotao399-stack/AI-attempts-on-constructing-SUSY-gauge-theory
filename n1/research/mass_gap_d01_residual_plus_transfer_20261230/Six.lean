import MassLift.ColorSum
import MassLift.SpinProbes

/-! An explicit basis of the classical weight-six quotient. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff
open Module

theorem spin_span : pairSpan = ⊤ := by
  have a : polyDim 6 ≤ (pairSpan.map view).comap classicalZero.mkQ := by
    rw [invariant_pairs]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨α,β⟩,rfl⟩
    exact spin_mem α β
  apply top_unique
  intro V _
  obtain ⟨P,hp,he⟩ := (show V.val.val ∈ labelsUpTo 6 from V.property)
  obtain ⟨W,hW,e⟩ := Submodule.mem_map.1 (a hp)
  have eq : W = V := view_injective (e.trans he)
  exact eq ▸ hW

theorem spin_independent : LinearIndependent ℂ pairLabel := by
  apply Fintype.linearIndependent_iff.2
  intro c h p
  have e := congrArg (spinRead p) h
  rw [map_sum,map_zero,Finset.sum_eq_single p] at e
  · rw [map_smul] at e
    exact (smul_eq_zero.1 e).resolve_right (spin_live p)
  · intro q _ hq
    rw [map_smul,spin_off p q hq,smul_zero]
  · simp

def spinBasis : Basis SpinPair ℂ Third := Basis.mk spin_independent spin_span.ge

theorem six : finrank ℂ Third = 6 :=
  (finrank_eq_card_basis spinBasis).trans spin_count

#print axioms MassLift.spin_span
#print axioms MassLift.spin_independent
#print axioms MassLift.spinBasis
#print axioms MassLift.six

end MassLift
end
