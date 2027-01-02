import TargetLocalNoise.Integrated

/-! A genuine chart, edge patch, and finite response array. The polynomial controls concern the same random map and density. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open TargetLocalWard Paper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ+} {ρ : Chart N} {P : Set (Edge N)} {f : GaugeField N → ℂ}
variable {M r s a : ℝ} {T : E →L[ℝ] Frame N}
variable {A : Ω → E → Frame N} {Q : Ω → E → ℂ} {B K : Ω → ℝ}
open Metric
variable {V : Ω → ℝ}
variable {I : Type*} [Fintype I] [Nonempty I] {G : I → Ω → ℝ}
variable {p q : ℕ} {m v R D : ℝ} [IsProbabilityMeasure μ]
variable {J : Type*} [Fintype J] {C L : ℝ}

theorem row_law (ρ : Chart N) (inv : ∀ g U, f (gaugeTransform g U) = f U)
    (dep : ∀ U V, (∀ e ∈ P, U e = V e) → f U = f V) (h0 : f 1 = 0)
    (b : Lattice N) {n : ℕ} (hn : n < N.val)
    (box : ∀ e ∈ P, (e.1 e.2 - b e.2).val < n)
    (W : Fin 3 → Edge N → J → ℝ) (H : Fin 3 → Fin 4 → J → ℝ)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hc' : C ≤ L)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hW : ∀ i e, ∑ j, ‖W i e j‖ ≤ C / L)
    (hH : ∀ i, ∀ e ∈ P, ∑ j, ‖W i e j - H i e.2 j‖ ≤ C / L ^ 2) :
    LocalLaw ρ P f (fromRows W) (C/L) (C/L^2) a ∧ ‖fromRows W‖ ≤ C/L := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  exact ⟨⟨of_invariant inv dep, lift_interval b n hn box, h0, fromRows_osc H hH,
    by positivity, by positivity, (div_le_one hL).mpr hc', ha, ha'⟩,
    fromRows_le (by positivity) hW⟩

variable {Z : Ω → (J → ℝ) → Frame N} {Wgt : Ω → (J → ℝ) → ℂ}

theorem rows_gaussian (ρ : Chart N) (inv : ∀ g U, f (gaugeTransform g U) = f U)
    (dep : ∀ U V, (∀ e ∈ P, U e = V e) → f U = f V) (h0 : f 1 = 0)
    (b : Lattice N) {n : ℕ} (hn : n < N.val)
    (box : ∀ e ∈ P, (e.1 e.2 - b e.2).val < n)
    (W : Fin 3 → Edge N → J → ℝ) (H : Fin 3 → Fin 4 → J → ℝ)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hc' : C ≤ L)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : 0 ≤ M)
    (hW : ∀ i e, ∑ j, ‖W i e j‖ ≤ C / L)
    (hH : ∀ i, ∀ e ∈ P, ∑ j, ‖W i e j - H i e.2 j‖ ≤ C / L ^ 2)
    (hp : ∀ᵐ w ∂μ, Data ρ f (fromRows W) M (C/L) a Z Wgt B V K w)
    (hb : AEMeasurable B μ) (hv : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (g : Marginals μ G m v) (hm' : 0 ≤ m) (hv' : 0 ≤ v)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hg : ∀ᵐ w ∂μ, Growth G p q R D B V K w)
    {S : Set (J → ℝ)} (hs : ball 0 1 ⊆ closure S)
    (he : ∀ x ∈ S, AEStronglyMeasurable (fun w => readout ρ f Z Wgt w x) μ) :
    Six μ ρ f Z Wgt (priceAt C L (4*M) (R * costMoment (Fintype.card I) p m v)
      (noiseCost (Fintype.card I) p q m v R D) a) := by
  obtain ⟨h,ht⟩ := row_law ρ inv dep h0 b hn box W H hl hc hc' ha ha' hW hH
  exact gaussian_full h hl hc hc' ht hm hp hb hv hk g hm' hv' hr hd hg hs he

end
end TargetLocalNoise

#print axioms TargetLocalNoise.row_law
#print axioms TargetLocalNoise.rows_gaussian
