import StripOneSided

/-! # Uniform one-sided response criterion for the graded physical test

A mass ratio bounded by D N^r on the original law is paid for with
r additional powers in the heat schedule and in the site response.
The test may use both parities and gauge-dependent coefficients.
-/
namespace Paper.Reflection
open Occupied Filter
open scoped ComplexOrder Topology
noncomputable section
universe u
variable {N : ℕ+}

theorem stripMassResponse_one_sided_power (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    {m C D : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {r q : ℕ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N,
      ∃ u : ℂ, 0 ≤ u ∧ ‖stripMassResponse β hw O m x t + u‖ ≤
        C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^(4+r)) :
    let V := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
    V m / V 0 ≤ D * (N.val:ℝ)^r →
    ∃ u v : ℂ, 0 ≤ u ∧ 0 ≤ v ∧ fieldStripResidual β hw O m u v ≤
      (16*D*C) * (Real.log (N.val:ℝ)^q / (N.val:ℝ)) +
      (24576*D*C) * (Real.log (N.val:ℝ)^(2+q) / (N.val:ℝ)) := by
  intro V hV
  obtain ⟨u,hu,he⟩ := stripMassResponse_one_sided β hw O ht hm hm1 hb
  refine ⟨u,0,hu,le_rfl,(min_le_left _ _).trans ?_⟩
  have hn : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hx := zero_lt_one.trans_le hn
  have hl := Real.log_nonneg hn
  have hcard : ((stripSites N).card:ℝ) ≤
      4 * ((2 + ⌈3072 * Real.log (N.val:ℝ)^2⌉₊*2 : ℕ):ℝ) * (N.val:ℝ)^3 := by
    exact_mod_cast traceStrip_card N 3 _
  have hk := Nat.ceil_lt_add_one (show 0 ≤ 3072 * Real.log (N.val:ℝ)^2 by positivity)
  have hc : ((stripSites N).card:ℝ) ≤
      4 * (2 + (3072 * Real.log (N.val:ℝ)^2 + 1)*2) * (N.val:ℝ)^3 := by
    push_cast at hcard
    exact hcard.trans (by gcongr)
  refine (mul_le_mul hV he (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add _ 4,pow_add _ 2]
  field_simp
  ring

theorem gradedFieldProducts_strip_power_uniform (n : ℕ → ℕ+)
    (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (k q : ℕ) {A R C D ε : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let N := n j
      Even N.val →
      ∀ (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
        (a e d r : ℕ) (m : ℝ), 0 < m → m ≤ 1 → m⁻¹ ≤ (N.val:ℝ)^d →
      ((2*(e+(a+d)*k)+r+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ) →
      let V := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
      V m / V 0 ≤ D * (N.val:ℝ)^r →
      ∀ (Z : Matrix Field Field ℂ) {ι : Type u} (s : Finset ι)
        (l : ι → List (Lattice N × Field)) (c : ι → C(GaugeField (N*2), ℂ)),
      (∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0) →
      (∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2) →
      (∀ i ∈ s, ∀ U V : GaugeField (N*2),
        (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V) →
      (∀ i ∈ s, (l i).length ≤ k) →
      (∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e) →
      (∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a) →
      let O := gradedFieldProductsPair (opposite N) Z s l c
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ∃ u : ℂ, 0 ≤ u ∧
        ‖stripMassResponse β hw O m x t + u‖ ≤ C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^(4+r)) →
      ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ < ε := by
  have hn' : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hl (i : ℕ) : Tendsto (fun j => Real.log ((n j).val:ℝ)^i / ((n j).val:ℝ))
      atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.log x ^ i / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 i one_ne_zero
    exact he.comp hn'
  have hδ := ((hl q).const_mul (16*D*C)).add ((hl (2+q)).const_mul (24576*D*C))
  rw [mul_zero,mul_zero,zero_add] at hδ
  filter_upwards [gradedFieldProducts_strip_uniform.{u} n hn k hA hR hD hε hδ] with j hj
  intro N hN β w hw a e d r m hm hm1 hd hp V hV Z ι s l c hZ hs hL hk hc hrow O hb
  exact hj hN β hw a e d r m hm hm1 hd hp hV Z s l c hZ hs hL hk hc hrow
    (stripMassResponse_one_sided_power β hw O (gradedFieldProductsPair_tame _ _ _ _ _)
      hm hm1 hC hD hb hV)

end
end Paper.Reflection
