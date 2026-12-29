import VisibleModes.VisibleVector

/-! The same measurable subevent and the same nonvanishing summand
work for every observer, including history-dependent choices. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
local notation "R" => s.reference
local notation "a₀" => s.reference.spacing
local notation "μ" => PositiveHistory.sea s.reference Y.draw.law Y.draw.links s.mass

theorem VisibleFamily.witness [NeZero n] (hr : 0 < s.rho) (h1 : s.mass < 1)
    (b : ℝ) (ω : Ω) (h : ω ∈ Y.hit b) :
    gaugeDensity s.reference.beta (Y.draw.links ω) ≠ 0 ∧
    ∃ i, Y.coeff i ω ≠ 0 ∧ visible_low s (Y.draw.links ω) (Y.rows i ω) b ≠ 0 ∧
      ∀ {J : Type} [Fintype J] (B : Matrix J s.reference.slots ℂ) {j : ℕ},
        0 < j → B.rank + j ≤ n →
        j ≤ visible_rank (Y.rows i ω) (visible_cut s (Y.draw.links ω) b) B ∧
        j ≤ finrank ℂ (LinearMap.range (visible_cut s (Y.draw.links ω) b).mulVecLin ⊓
          LinearMap.ker B.mulVecLin : Submodule ℂ (s.reference.slots → ℂ)) ∧
        ∃ v : Test s.reference.slots, rowPower v = 1 ∧ B *ᵥ v = 0 ∧
          Y.rows i ω *ᵥ v ≠ 0 ∧ rowPower (overlap (Y.draw.links ω) *ᵥ v) < (a₀*b)^2 ∧
          ∀ c : ℝ, b ≤ c →
            visible_cut s (Y.draw.links ω) c *ᵥ v = v ∧
            ∀ G : Matrix s.reference.slots J ℂ,
              (visible_cut s (Y.draw.links ω) c * (G*B) *
                visible_cut s (Y.draw.links ω) c) *ᵥ v = 0 := by
  have hu := Y.admitted b ω h
  obtain ⟨i,hi,hw⟩ := Y.some_read b ω h
  refine ⟨hu,i,hi,hw,?_⟩
  intro J _ B j hj he
  obtain ⟨p,q,_⟩ := visible_massive_hit s _ hu hr (Y.rows i ω) B h1 b hw he
  obtain ⟨v,e,hb,hx,hd,hc⟩ := visible_vector s _ hu (Y.rows i ω) B b (hj.trans_le p)
  exact ⟨p,q,v,e,hb,hx,hd,fun c hcb => ⟨hc c hcb,
    visible_factor s B _ v (hc c hcb) hb⟩⟩

#print axioms XuGap.VisibleFamily.witness
end XuGap
