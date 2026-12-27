import XuGap.ConeOrbit

/-!
# Projective covariance for every stabilizer at almost every momentum
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {P R G : Type*} [MeasurableSpace P] [TopologicalSpace R]
    [TopologicalSpace.SeparableSpace R] [Nonempty R]
    [Group G] [MeasurableSpace G] {μ : Measure P} [SigmaFinite μ] {s : P → R → ℝ}
    (a : SpectralOrbit G μ s) (η : Measure G) [SFinite η]

theorem SpectralOrbit.dense :
    ∀ᵐ p ∂μ, ∀ᵐ g ∂η, (∃ i, 0 < s p (TopologicalSpace.denseSeq R i)) → ∃ c : ℝ, 0 < c ∧ ∀ v, a.moved g p v = c * s p v := by
  let d := TopologicalSpace.denseSeq R
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq R
  have h : ∀ᵐ p ∂μ, ∀ᵐ g ∂η, ∀ i, 0 < s p (d i) → 0 < a.moved g p (d i) := by
    simp only [ae_all_iff]
    intro i
    filter_upwards [a.positive η (d i)] with p hp
    exact fun hpos => hp.mono fun _ h => h hpos
  have t : ∀ᵐ p ∂μ, ∀ᵐ g ∂η, ∀ i j,
      s p (d i) * a.moved g p (d j) = s p (d j) * a.moved g p (d i) := by
    simp only [ae_all_iff]
    exact fun i j => a.cross η (d i) (d j)
  filter_upwards [h,t] with p hp tp
  filter_upwards [hp,tp] with g hg tg
  intro hex
  obtain ⟨i,hi⟩ := hex
  refine ⟨a.moved g p (d i) / s p (d i), div_pos (hg i hi) hi, ?_⟩
  have hcont : Continuous (a.moved g p) := (a.cont _).comp (a.cr g)
  exact congrFun (hd.equalizer hcont (continuous_const.mul (a.cont p)) (by
    funext j
    simp only [Function.comp_apply]
    rw [div_mul_eq_mul_div,eq_div_iff hi.ne',mul_comm, tg i j,mul_comm]))


variable [MeasurableMul₂ G] [MeasurableInv G] [η.IsMulLeftInvariant] [NeZero η]

/- Use g and gh in the same full-measure set. The element h may depend
arbitrarily on p. No measurable choice of standard boosts is required. -/
include η in
theorem SpectralOrbit.stabilizer :
    ∀ᵐ p ∂μ, ∀ h : G, a.act h p = p →
      ∃ c : ℝ, 0 < c ∧ ∀ v, s p (a.row h v) = c * s p v := by
  filter_upwards [a.dense η] with p hp
  intro h hh
  by_cases hex : ∃ i, 0 < s p (TopologicalSpace.denseSeq R i)
  · haveI : (ae η).NeBot := ae_neBot.mpr (NeZero.ne η)
    obtain ⟨g,hg,hgh⟩ := (hp.and ((quasiMeasurePreserving_mul_right η h).ae hp)).exists
    obtain ⟨c,hc,cc⟩ := hg hex
    obtain ⟨d,hd,dd⟩ := hgh hex
    refine ⟨d/c,div_pos hd hc,fun v => ?_⟩
    have e := dd v
    simp only [SpectralOrbit.moved,a.act_mul,a.row_mul,hh] at e
    rw [div_mul_eq_mul_div,eq_div_iff hc.ne',mul_comm,← cc]
    exact e
  push_neg at hex
  have hz : s p = fun _ => 0 :=
    (TopologicalSpace.denseRange_denseSeq R).equalizer (a.cont _) continuous_const <|
      funext fun i => le_antisymm (hex i) (a.nonneg _ _)
  exact ⟨1,one_pos,fun v => by simp [hz]⟩

#print axioms XuGap.SpectralOrbit.dense
#print axioms XuGap.SpectralOrbit.stabilizer

end XuGap
