import D4Bridge.CompactRotationGap
import XuGap.NativeOriginalFullRead947

/-! Identify the full compact observation on any two included band vectors. The separate shrinking and cutoff limits need no common rate. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

omit [CompleteSpace H] in
theorem power_symmetric (J : JointSpectrum H) (m : ℕ) {c : ℝ} (hc : 0 < c)
    (u v : H) : ⟪J.powerCut m c u,v⟫_ℂ = ⟪u,J.powerCut m c v⟫_ℂ := by
  have ep (x : H) : J.cut c (J.powerCut m c x) = J.powerCut m c x :=
    DFunLike.congr_fun ((J.power_family m).left hc le_rfl) x
  have ee (x : H) : J.damp m (J.powerCut m c x) = J.cut c x :=
    DFunLike.congr_fun (J.damp_cancel m hc) x
  calc
    _ = ⟪J.powerCut m c u,J.cut c v⟫_ℂ := by rw [← (J.cut_band c).hermitian,ep]
    _ = ⟪J.cut c u,J.powerCut m c v⟫_ℂ := by rw [← ee v,← damp_inner,ee]
    _ = _ := by rw [(J.cut_band c).hermitian,ep]

theorem literal_band (C : MultipletChart Z F) (h : x ≠ y)
    (a b : V) (t : ℝ) {c : ℝ} (hc : 0 < c) (u v : H) :
    fullLineRead C h a b t ((J.input c).includeBand u) ((J.input c).includeBand v) =
      ⟪u,C.linePair physicalUnit x y a b (Real.exp (-t)) c v⟫_ℂ := by
  have h' : Real.exp (-t) • x ≠ Real.exp (-t) • y :=
    fun e => h (smul_right_injective _ (Real.exp_pos (-t)).ne' e)
  have e : CoherentSlice J physicalUnit
      (chartPair C (Real.exp (-t) • x) (Real.exp (-t) • y) a b) := (chart_buffer C h' a b).1
  apply tendsto_nhds_unique (full_line_hlim C h a b t _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
  have eq : compressed (J.cut c) (chartPair C (Real.exp (-t) • x) (Real.exp (-t) • y) a b n) = chartPair C (Real.exp (-t) • x) (Real.exp (-t) • y) a b c :=
    by simpa only [physicalUnit,mul_one] using e hc hn
  change ⟪u,chartPair C (Real.exp (-t) • x) (Real.exp (-t) • y) a b c v⟫_ℂ =
    ⟪J.cut c u,chartPair C (Real.exp (-t) • x) (Real.exp (-t) • y) a b n (J.cut c v)⟫_ℂ
  rw [(J.cut_band c).hermitian,← eq]
  rfl

#print axioms XuGap.NativeSchwartz.power_symmetric
#print axioms XuGap.NativeSchwartz.literal_band
end XuGap.NativeSchwartz
