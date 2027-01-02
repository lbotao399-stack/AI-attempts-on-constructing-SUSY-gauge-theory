import StripFieldPower
import FieldSchwinger
import FamilyCompact

/-! # The original-law strip criterion on a fixed physical continuum family

Positive-time, time-ordered Schwartz tests may have different ranks.
The only required response is for the whole graded family. A one-sided
orientation error suffices in the passage to the Schwinger form.
-/
namespace Paper.Reflection
open Occupied Filter MeasureTheory
open scoped ComplexOrder SchwartzMap Topology
noncomputable section
universe u

variable {ι : Type u} [Fintype ι] {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → Field) (f : ∀ i, 𝓢(Fin (k i) → Space,ℂ))
    (hf : ∀ i, TimeOrdered (f i))
    (hp : ∀ i, ∀ y ∈ tsupport (f i), ∀ j, 0 < y j 3)
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ) (hw : IsCutoff w)
    (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hN : ∀ᶠ n in atTop, Even (N n).val)
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
    (hZ : ∀ n z i, ¬ (z.fermionic ↔ i.fermionic) → Z n z i = 0)
    (p d r : ℕ) {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ᶠ n in atTop, ∀ z, ∑ i, ‖Z n z i‖ ≤ R * ((N n).val:ℝ)^p)
    (hV : ∀ᶠ n in atTop,
      let V := massPartition (opposite (N n)) (weightLaw (wilsonFamily (N n) (β n) hw))
      V (((N n).val:ℝ)^d)⁻¹ / V 0 ≤ D * ((N n).val:ℝ)^r)

include hf hp ha hz hN hn hZ hR hD hrow hV

theorem strip_family_sign {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop,
      let O := pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n)
      ∃ u v : ℂ, 0 ≤ u ∧ 0 ≤ v ∧
        fieldStripResidual (β n) hw O (((N n).val:ℝ)^d)⁻¹ u v ≤ δ n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ z : ℂ, 0 ≤ z ∧
      ‖z - expectation (β n) w (pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n))‖ < ε := by
  intro ε hε
  have hn' : Tendsto (fun n => (N n).val) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (t:ℝ)),
      hz.eventually (gt_mem_nhds zero_lt_one)] with n hv hy
    exact_mod_cast hv.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hy.le)
  let g : ∀ i, (Fin (k i) → Space) → ℂ := fun i => f i
  let K := Finset.univ.sup k
  obtain ⟨A,hA,hc⟩ := familyWeight_timeOrdered f hf N a (Eventually.of_forall ha) hz
  have hwin := eventually_all.mpr fun i => positiveWindow_eventually (hf i) (hp i) N a ha hz hn
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn')).eventually
    (eventually_ge_atTop ((2*(0+(p+d)*K)+r+d+9:ℕ):ℝ))
  filter_upwards [gradedFieldProducts_strip_uniform.{u} N hn' K hA hR hD hε hδ,
    hN,hV,hrow,hwin,hc,hb,hlog] with n he heven hv hr hwN hcN hbN hlogN
  obtain ⟨ht,ht1,hd⟩ := inverse_power_mass (N n) d
  refine he heven (β n) hw p 0 d r _ ht ht1 hd hlogN hv (Z n) (familySupport g (a n) (N n))
    (familyWord m) (fun i => ContinuousMap.const _ (familyWeight g (a n) i))
    (hZ n) ?_ (fun _ _ _ _ _ => rfl) ?_ ?_ hr hbN
  · intro i hi y hy
    have h := familySupport_positive m g (a n) (ha n) hwN i hi y hy
    omega
  · intro i _
    simp only [familyWord,siteWord,List.length_ofFn]
    exact Finset.le_sup (f:=k) (Finset.mem_univ i.1)
  · intro U
    rw [pow_zero,mul_one]
    exact hcN

theorem strip_schwinger_sign {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop,
      let O := pairedFamily (N:=N n) (Z n) m (fun i => ⇑(f i)) (a n)
      ∃ u v : ℂ, 0 ≤ u ∧ 0 ≤ v ∧
        fieldStripResidual (β n) hw O (((N n).val:ℝ)^d)⁻¹ u v ≤ δ n)
    {S : Type} [MeasurableSpace S] (P : Measure S) (T : S → QuantumTheory)
    (h : ∀ {b : ℕ} (l : Fin b → Field) (φ : 𝓢(Fin b → Space,ℂ)), TimeOrdered φ →
      Integrable (fun s => (T s).schwinger l φ) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ)
        atTop (𝓝 (∫ s, (T s).schwinger l φ ∂P)))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ y : ℂ, 0 ≤ y ∧
      ‖orientationDifference (N:=N n) m f (a n) (β n) w (Z n) + y‖ < ε) :
    0 ≤ ∫ s, schwingerFamily m f (T s) ∂P := by
  have hs := strip_family_sign m f hf hp N a β w hw Z ha hz hN hn hZ p d r hR hD hrow hV hδ hb
  apply complex_nonneg_of_approx
    (pairedFamily_corrected_limit m f hf hp N a β w Z ha hz P T h hw hN hn hZ)
  intro ε hε
  filter_upwards [hs _ (half_pos hε),hd _ (half_pos hε)] with n hq hy
  obtain ⟨q,hq,hq'⟩ := hq
  obtain ⟨y,hy,hy'⟩ := hy
  refine ⟨q+y,add_nonneg hq hy,?_⟩
  rw [show ∀ x d : ℂ, q + y - (x - d) = q - x + (d + y) from fun _ _ => by abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hq' hy').trans_eq (add_halves ε))

end
end Paper.Reflection
