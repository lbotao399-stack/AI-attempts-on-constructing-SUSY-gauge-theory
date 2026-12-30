import MassGapBootstrap
import XuGap.EnergyDomain

/-!
# Passing to products on the smooth energy domain

For a fixed output weight the error tends to zero in the operator
seminorm from a fixed higher input weight. This permits composition
before compression, with no intermediate cutoff.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}
  {A B : Module.End ℂ D} {F G : ℕ → Module.End ℂ D}

def SmoothBound (E : EnergyPieces D H) (A : Module.End ℂ D) : Prop :=
  ∀ r, ∃ (q : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ u, E.p r (A u) ≤ C * E.p q u

theorem SmoothBound.mul (a : SmoothBound E A) (b : SmoothBound E B) :
    SmoothBound E (A*B) := by
  intro r
  obtain ⟨s,C,hc,ha⟩ := a r
  obtain ⟨q,M,hm,hb⟩ := b s
  refine ⟨q,C*M,mul_nonneg hc hm,fun u => ?_⟩
  rw [mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb u) hc)

end XuGap
