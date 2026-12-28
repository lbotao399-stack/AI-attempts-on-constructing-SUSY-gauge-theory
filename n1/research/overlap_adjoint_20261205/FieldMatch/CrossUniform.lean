import CrossLimit

/-!
# Uniform convergence of each ordering on compact paths

No angular derivative of a short distance remainder is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]

theorem cross_uniform (v w : V) (d : ℝ) (x : K → FourMomentum)
    (hx : Continuous x) {δ : ℝ} (hδ : 0 < δ) (sep : ∀ k, δ ≤ |(x k).1|) :
    TendstoUniformly (fun e k => ordered_cross C v w (x k) d e)
      (fun k => separated_cross C v w (x k) d) atTop := by
  obtain ⟨g,hg,h⟩ := cross_summable C v w d hδ
  let mid : ℝ → C(K,Op H) := fun e =>
    ⟨fun k => cross_middle C v w (x k) d e,(cross_continuous C v w d e).comp hx⟩
  let side : C(K,Op H) :=
    ⟨fun k => end_left J (x k) d,(continuous_end J d).comp hx⟩
  obtain ⟨B,hB⟩ := unit_limit mid hg (h.mono fun _ hn e he hu =>
    ContinuousMap.dist_le_iff_of_nonempty.mpr fun k => hn e he hu (x k) (sep k))
  have ha : Tendsto (fun e => side * mid e * side) atTop (𝓝 (side * B * side)) :=
    (tendsto_const_nhds.mul hB).mul tendsto_const_nhds
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp ha
  have eq (k : K) : separated_cross C v w (x k) d = (side * B * side) k := by
    have ht := hu.tendsto_at k
    apply tendsto_nhds_unique (cross_limit C v w (x k) (abs_pos.mp (hδ.trans_le (sep k))) d)
    exact ht.congr' (Eventually.of_forall fun _ => (cross_ends C v w _ _ _).symm)
  simp_rw [eq,cross_ends]
  exact hu

theorem cross_uniform_on (v w : V) (d : ℝ) (x : ℝ → FourMomentum)
    (hx : Continuous x) {I : Set ℝ} (hi : IsCompact I) (hne : I.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (sep : ∀ k ∈ I, δ ≤ |(x k).1|) :
    TendstoUniformlyOn (fun e k => ordered_cross C v w (x k) d e)
      (fun k => separated_cross C v w (x k) d) atTop I := by
  letI : CompactSpace I := isCompact_iff_compactSpace.mp hi
  letI : Nonempty I := hne.to_subtype
  have a := cross_uniform C v w d (fun k : I => x k) (hx.comp continuous_subtype_val)
    hδ (fun k => sep _ k.property)
  rw [Metric.tendstoUniformly_iff] at a
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε => (a ε hε).mono fun _ hn k hk => hn ⟨k,hk⟩

#print axioms XuGap.EnergyUnits.cross_uniform
#print axioms XuGap.EnergyUnits.cross_uniform_on
end EnergyUnits
end XuGap
