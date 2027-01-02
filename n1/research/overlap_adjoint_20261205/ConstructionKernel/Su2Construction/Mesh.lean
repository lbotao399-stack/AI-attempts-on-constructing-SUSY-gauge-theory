import Su2Construction.Boundary

/-! Realization on every even mesh at prescribed side and bare coupling.
The positive residual mass is free subject to its original upper bound. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1WilsonFrameU01 ActualU2APShiftPower ActualU2GaugeMass

theorem stage_at_side (d : Geometry) (L β : ℝ) (hL : 0 < L) (hβ : 0 ≤ β) :
    (∃ ρ : ℝ, 0 < ρ ∧ L / d.n * ρ ≤ 1) ∧
    ∀ ρ : ℝ, 0 ≤ ρ → L / d.n * ρ ≤ 1 →
    ∃ s : ActualU1ResidualStage,
      s.reference.geometry = d ∧ s.reference.beta = β ∧
      s.reference.spacing = L / d.n ∧
      (s.reference.geometry.n : ℝ) * s.reference.spacing = L ∧ s.rho = ρ ∧
      s.mass = L / d.n * ρ ∧ 0 < s.Z.re ∧ s.Z.im = 0 ∧
      s.read 0 (fun _ j => Fin.elim0 j) = 1 := by
  have hn : (0 : ℝ) < d.n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d.n)
  have ha := div_pos hL hn
  refine ⟨⟨_,inv_pos.mpr ha,(mul_inv_cancel₀ ha.ne').le⟩,?_⟩
  intro ρ hρ h
  let s : ActualU1ResidualStage := ⟨⟨d,L/d.n,ha,β,hβ⟩,ρ,hρ,h⟩
  have hp := residual_bound s
  exact ⟨s,rfl,rfl,rfl,mul_div_cancel₀ L hn.ne',rfl,rfl,hp.1,hp.2.1,hp.2.2.2.1⟩

theorem mass_range (d : ℕ → Geometry) (L : ℝ)
    (hd : Tendsto (fun j => (d j).n) atTop atTop)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝[>] 0)) :
    ∀ᶠ j in atTop, 0 < ρ j ∧ L / (d j).n * ρ j ≤ 1 := by
  have ht : Tendsto (fun j => L / (d j).n * ρ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_natCast_atTop_atTop.comp hd).const_div_atTop L).mul
      (tendsto_nhds_of_tendsto_nhdsWithin hρ)
  exact (tendsto_nhdsWithin_iff.mp hρ).2.and (ht.eventually (ge_mem_nhds zero_lt_one))

end XuGap.Su2Construction
end
