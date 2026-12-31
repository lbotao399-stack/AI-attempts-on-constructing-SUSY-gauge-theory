import ChargeLimit.CommonTwo
import ChargeLimit.OneTable
import ChargeLimit.LogSample

/-! Sufficient quantitative versions. All small-scale tests refer to
boundary values of the limiting data. No statement about bare lattice
moments or coincident unsmeared fields is used here. -/
noncomputable section
open Paper MeasureTheory Filter Metric
open scoped Topology
namespace ChargeLimit.Ordered
open Physical Cells
variable {E : Data} {b : ℝ} {f : Test} {m : Word → ℂ}

/-- Even a recurrent two-sided bound after log normalization suffices. -/
def LogBand (m : Word → ℂ) (f : Test) (b : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (A B : ℝ), Tendsto r atTop (𝓝[>] 0) ∧ 0 < A ∧
    ∃ᶠ n in atTop, A ≤ ‖samplePair m f b (r n)‖ ∧ ‖samplePair m f b (r n)‖ ≤ B

theorem LogBand.sample (h : LogBand m f b) : LogSample m f b := by
  obtain ⟨r,A,B,hr,ha,hf⟩ := h
  let K := closedBall (0:ℂ) B ∩ {z | A ≤ ‖z‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hp : ∃ᶠ n in atTop, samplePair m f b (r n) ∈ K :=
    hf.mono fun _ hn => ⟨mem_closedBall_zero_iff.mpr hn.2,hn.1⟩
  obtain ⟨c,hc,φ,hφ,ht⟩ := hk.tendsto_subseq' (x:=fun n => samplePair m f b (r n)) hp
  exact ⟨r ∘ φ,c,hr.comp hφ.tendsto_atTop,norm_pos_iff.mp (ha.trans_le hc.2),ht⟩

theorem WightmanData.of_log (W : WightmanData E)
    (hi : (∫ x, f x) ≠ 0) (hb : b < 8) (h : LogSample E.moment f b) : RunningData E := by
  let V := W.wightman W.energy
  have he := W.number (kin V)
  refine ⟨W,?_⟩
  rw [← he] at h ⊢
  exact h.running V hi hb

/-- The exponent two uses the convention fₛ(sx) = f(x). -/
theorem WightmanData.of_tile (W : WightmanData E)
    (h : LogBand E.moment (tile standard) 2) : RunningData E :=
  W.of_log (by rw [tile_integral]; exact one_ne_zero)
    (by norm_num) h.sample

variable (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
  {D : S → Data} {L : Regulators}

theorem SignedLimits.construct_log (h : SignedLimits L P D)
    (hw : ∀ᵐ s ∂P, WightmanData (D s)) (hi : (∫ x, f x) ≠ 0)
    (hb : b < 8) (hl : ∀ᵐ s ∂P, LogSample (D s).moment f b)
    (he : (∫ s, dataScore B (D s) ∂P) = 0) : Paper.SuperYangMills := by
  apply h.running_construct B _ he
  filter_upwards [hw,hl] with s hs hu
  exact hs.of_log hi hb hu

theorem Regulators.Converges.construct_log (h : L.Converges)
    (hw : WightmanData L.table) (hl : LogBand L.table.moment (tile standard) 2)
    (hp : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.signed.finite_two B (Eventually.of_forall fun _ => hw.of_tile hl) hp

end ChargeLimit.Ordered
