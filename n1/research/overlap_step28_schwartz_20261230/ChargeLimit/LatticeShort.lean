import ChargeLimit.LatticeComparison
import ChargeLimit.EuclideanConstruction

/-! A finite-regulator sufficient condition. All choices of scale,
normalization and separation are independent of the vacuum sector. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Free
open Ordered Physical Tubes

variable {r z : ℕ → ℝ} {L : Regulators} {g : Test} {A : ℝ}

theorem LatticeComparison.estimates (p : LatticeComparison L g r z)
    (h : L.Converges) (hg : Probe g)
    (ha : A ≠ 0) (hz : Tendsto (fun n => normalization (r n) (z n)) atTop (𝓝 A)) :
    EuclideanEstimates L.table g 2 := by
  have hne : ∀ᶠ n in atTop, z n ≠ 0 := by
    filter_upwards [hz.eventually (isOpen_ne.mem_nhds ha)] with n hn he
    apply hn
    simp [normalization,he]
  let c := (A:ℂ)^2 * mean g
  refine ⟨r,c,p.pos,p.scale,mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ha)) hg.mean_ne,?_,?_⟩
  · apply (((Complex.continuous_ofReal.continuousAt.tendsto.comp hz).pow 2).mul
      (p.pair h hg)).congr'
    filter_upwards [hne] with n hn using normalize_pair _ _ (p.pos n) hn
  intro ε he
  have ht : Tendsto (fun j : ℕ => A^4 * (doubleMean g j).re) atTop (𝓝 (‖c‖^2)) :=
    (factorized hg A).comp tendsto_natCast_atTop_atTop
  obtain ⟨j,⟨hj,hu⟩,hv⟩ := ((p.upper h hg).and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  have ha' : Tendsto (fun δ : ℝ => A^4 * ((doubleMean g j).re + δ))
      (𝓝[>] 0) (𝓝 (A^4 * (doubleMean g j).re)) := by
    have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using (hd.const_add (doubleMean g j).re).const_mul (A^4)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hk⟩ := (hpos.and
    (ha'.eventually (gt_mem_nhds hv))).exists
  have hq := (hz.pow 4).mul_const ((doubleMean g j).re + δ)
  filter_upwards [hu δ hδ,hq.eventually (gt_mem_nhds hk),hne] with q hq' hq'' hn
  refine ⟨j * r q,hj.scale (p.pos q),?_⟩
  rw [← normalize_double _ _ _ (p.pos q) hn]
  exact (mul_le_mul_of_nonneg_left hq' (by positivity)).trans hq''.le

def LatticeShort (L : Regulators) : Prop :=
  ∃ (g : Test) (r z : ℕ → ℝ), Probe g ∧ Matched r z ∧ LatticeComparison L g r z

theorem LatticeShort.estimates (p : LatticeShort L) (h : L.Converges) :
    ∃ g : Test, Before g ∧ (∫ x, g x) ≠ 0 ∧ EuclideanEstimates L.table g 2 := by
  obtain ⟨g,r,z,hg,⟨β,K,hk,hc,hm⟩,he⟩ := p
  exact ⟨g,hg.toBefore,hg.integral,he.estimates h hg
    (inv_ne_zero (mul_pos slope_pos hk).ne') (normalization_limit hk hc hm)⟩

theorem construct (B : TestFamily) {k : ℕ} (h : AggregateLimit L k)
    (p : LatticeShort L) (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills := by
  obtain ⟨g,hg,hi,he⟩ := p.estimates h.converges
  exact h.euclidean B hg hi (by norm_num) he hw

theorem construct_mean (B : TestFamily) {S : Type} [MeasurableSpace S] {P : Measure S}
    {D : S → Data} (h : SignedLimits L P D) (hw : ∀ᵐ s ∂P, WightmanData (D s))
    (p : LatticeShort L) (hz : (∫ s, dataScore B (D s) ∂P) = 0) : Paper.SuperYangMills := by
  obtain ⟨g,hg,hi,he⟩ := p.estimates h.converges
  exact h.construct_euclidean B hw hg hi he hz

end ChargeLimit.Free
