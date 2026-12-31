import SectorGap.Linked

/-!
# Calibrated family on the original zero lists

No energy reading, Ward coefficient floor or subtraction scalar
is part of the inputs. The twist still has to be
tested on the original pairs. The stress and positivity measurements
are independent physical obligations.
-/

noncomputable section
open LatticeGap LatticeDag.Energy
namespace SectorGap.Calibrated
open ZeroGrid

variable {fam : CouplingFamily} {d : Drive fam} {l K : ℕ} {C : ℝ}

def Inputs (d : Drive fam) (l K : ℕ) (C : ℝ) : Prop :=
  ∃ L : Listing d, L.Base l K C ∧ L.Twist ∧
    ∃ n₀ > 0, ∃ M : ℝ, Thin L n₀ M ∧ Linked L n₀ M

theorem Inputs.zeros (h : Inputs d l K C) (f : FluxNonneg) : ZeroGrid.Inputs d l K C := by
  obtain ⟨L,b,w,n₀,hn,M,g,s⟩ := h
  have rate := L.rate_iff.mp b.rate
  have cap := partitionSize L.scalar.formulas Recon.partitionHolomorphic
    rate (L.relative_iff.mp b.relative)
  have tw : EnergyGrid.Twist L.scalar.disk :=
    fun i => (L.statistic i (fun r => r.p-r.a)).mp (w i)
  exact ⟨L,b,L.checks_iff.mpr ((EnergyGrid.tests_iff cap rate f).mpr
    ⟨(EnergyGrid.twist_iff cap rate).mp tw,g.growth hn b.rate,s.sign hn b.rate⟩)⟩

end SectorGap.Calibrated

#print axioms SectorGap.Calibrated.Inputs.zeros
