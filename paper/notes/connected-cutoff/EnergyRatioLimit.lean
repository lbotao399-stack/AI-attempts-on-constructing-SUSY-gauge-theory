import EnergyRatioPeriod
import EnergyL1

/-! # From the finite trace ratio to the energy selection

The moving-coupling identity is used at one endpoint only. The derivative
is required off a closed countable set and only where the ratio is positive.
The conclusion concerns the working interval inside the enclosing interval.
-/
namespace Paper
open Set MeasureTheory Filter
open scoped Topology
noncomputable section

variable {a z b : ℝ} (hz : z ∈ Icc a b) {k : ℕ} (hk : 0 < k)
    (V : ℕ → ℝ) (r : ℕ → ℕ → ℝ → ℝ) (κ : ℕ → ℝ → ℝ) (e D : ℕ → ℕ → ℝ → ℝ)
    {q c K d L : ℝ} (hq : q < 1) (hV : ∀ i, 0 < V i)
    (hv : ∀ i, V i / V (i+k) = q)
    (hr : ∀ i l, ContinuousOn (r i l) (Icc a b))
    (hn : ∀ i l x, x ∈ Icc a b → 0 ≤ r i l x ∧ r i l x ≤ 1)
    (hg : ∀ i l, IntegrableOn (fun t => 4 * κ i t * e i l t) (Icc a b))
    (hder : ∀ i l, ∃ S : Set ℝ, IsClosed S ∧ S.Countable ∧
      ∀ x ∈ Ioo a b, x ∉ S → 0 < r i l x →
        HasDerivAt (energyTraceDeficit (V i) (r i l)) (4 * κ i x * e i l x) x)
    (hfirst : ∀ i < k, ∃ θ : ℝ, 0 < θ ∧ ∀ l, θ ≤ r i l b)
    (hmove : ∀ i l, ∃ y ∈ Icc a b, r (i+k) l b = r i (l+1) y)
    (hc : 0 < c) (hK : c ≤ K) (hd : 0 < d)
    (he : ∀ i l, IntegrableOn (e i l) (Icc a b))
    (hi : ∀ i l, IntegrableOn (fun x => e i l x ^ 2) (Icc a b))
    (hD : ∀ i l, IntegrableOn (fun x => Real.exp (d * D i l x)) (Icc a b))
    (hl : ∀ i l, (∫ x in Icc a b, e i l x^2) +
      (∫ x in Icc a b, Real.exp (d * D i l x)) ≤ L)
    (hs : ∀ B ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ l,
      ∀ᵐ x ∂volume.restrict (Icc a b), D i l x ≤ B → -e i l x ≤ ε)
    (hκ : ∀ i, ∀ᵐ x ∂volume.restrict (Icc a b), c ≤ κ i x ∧ κ i x ≤ K)

include hz hk hq hV hv hr hn hg hder hfirst hmove hc hK hd he hi hD hl hs hκ

theorem energy_ratio_limit :
    Tendsto (fun i => ⨆ l, energyTraceDeficit (V i) (r i l) b) atTop (𝓝 0) ∧
    ∀ j : ℕ → ℕ, Tendsto (fun i => ∫ x in Icc z b, |e i (j i) x|) atTop (𝓝 0) := by
  have hb : b ∈ Icc a b := ⟨hz.1.trans hz.2,le_rfl⟩
  have hp := energy_ratio_hierarchy hb.1 hk V r κ e hV hr hn hg hder (by
    intro i h l
    obtain ⟨θ,hθ,ht⟩ := hfirst i h
    exact ⟨b,hb,hθ.trans_le (ht l)⟩) (fun i l => ⟨b,hb,hmove i l⟩)
  have hq' : 0 ≤ q := (hv 0) ▸ (div_nonneg (hV 0).le (hV (0+k)).le)
  have hν : volume.restrict (Icc z b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono (Icc_subset_Icc_left hz.1) le_rfl
  refine energy_trace_limit hk hq' hq hν (fun i l => energyTraceDeficit (V i) (r i l) b)
    e D (fun i _ => κ i) hc hK hd (fun i l => ((hp i l).1 b hb).2)
    ?_ he hi hD hl hs (fun i _ => hκ i) hg ?_ ?_
  · intro i h
    obtain ⟨θ,hθ,ht⟩ := hfirst i h
    exact energy_ratio_first_box (hV i) hθ ht
  · intro i l
    rw [← (hp i l).2.2 z hz b hb hz.2]
    exact sub_le_self _ ((hp i l).1 z hz).2
  intro i l
  obtain ⟨y,hy,hm⟩ := hmove i l
  refine ⟨volume.restrict (Icc y b),
    Measure.restrict_mono (Icc_subset_Icc_left hy.1) le_rfl,?_⟩
  rw [← (hp i (l+1)).2.2 y hy b hb hy.2,sub_sub_cancel,← hv i]
  unfold energyTraceDeficit
  rw [hm]
  have h1 := hV i
  have h2 := hV (i+k)
  field_simp

theorem energy_ratio_zero (m A : ℕ → ℝ → ℝ)
    (hm : ∀ i, ∀ᵐ x ∂volume.restrict (Icc z b), e i 0 x = -m i x / A i x) :
    ∀ᵐ x ∂volume.restrict (Icc z b), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun i => e (ψ i) 0 x) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ i, D (ψ i) 0 x ≤ B) ∧
      ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ M P : ℝ, 0 < P →
        Tendsto (fun i => m (ψ (θ i)) x) atTop (𝓝 M) →
        Tendsto (fun i => A (ψ (θ i)) x) atTop (𝓝 P) → M = 0 ∧ -M / P = 0 := by
  have hν : volume.restrict (Icc z b) ≤ volume.restrict (Icc a b) :=
    Measure.restrict_mono (Icc_subset_Icc_left hz.1) le_rfl
  have h := energy_ratio_limit hz hk V r κ e D hq hV hv hr hn hg hder hfirst hmove
    hc hK hd he hi hD hl hs hκ
  refine ward_energy_selection (fun i => e i 0) (fun i => D i 0) m A hd
    (fun i => Integrable.mono_measure (he i 0) hν) (h.2 fun _ => 0)
    (fun i => Integrable.mono_measure (hD i 0) hν) (C:=L) ?_ hm
  intro i
  exact (integral_mono_measure hν (ae_of_all _ fun x => (Real.exp_pos _).le) (hD i 0)).trans
    ((le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg (e i 0 x))).trans (hl i 0))

end
end Paper
