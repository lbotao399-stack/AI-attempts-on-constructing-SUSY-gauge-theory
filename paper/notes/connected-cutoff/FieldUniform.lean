import FieldSign

/-! # Uniform finite-family sign bound without convergence of the moments -/
namespace Paper.Reflection
open Occupied Filter
open scoped ComplexOrder Topology
noncomputable section

theorem fieldProducts_sign_uniform (n : ℕ → ℕ+)
    (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (k q : ℕ) {A R C ε : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      let N := n j
      Even N.val →
      ∀ (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
        (a e d : ℕ) (m : ℝ), 0 < m → m ≤ 1 → m⁻¹ ≤ (N.val:ℝ)^d →
      ((2*(e+(a+d)*k)+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ) →
      let V := massPartition (opposite N) (stripPath (weightLaw (wilsonFamily N β hw)) 1)
      2*m*_root_.deriv V m ≤ V m →
      ∀ (Z : Matrix Field Field ℂ) {ι : Type*} (s : Finset ι)
        (l : ι → List (Lattice N × Field)) (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool),
      (∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0) →
      (∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2) →
      (∀ i ∈ s, productParity (l i) = b) →
      (∀ i ∈ s, ∀ U V : GaugeField (N*2),
        (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V) →
      (∀ i ∈ s, (l i).length ≤ k) →
      (∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e) →
      (∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a) →
      let O := fieldProductsPair (opposite N) Z s l c b
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ‖stripResponse β hw O x t‖ ≤
        C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^4) →
      ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ < ε := by
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hl (r : ℕ) : Tendsto (fun j => Real.log ((n j).val:ℝ)^r / ((n j).val:ℝ))
      atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.log x ^ r / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero
    exact he.comp ht
  have hh : Tendsto (fun j => 786744 * (A*(12*R)^k)^2 / ((n j).val:ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have he := hh.add (((hl q).const_mul (16*C)).add ((hl (2+q)).const_mul (24576*C)))
  rw [mul_zero,mul_zero,zero_add,zero_add] at he
  filter_upwards [hn.eventually (eventually_ge_atTop 393372),he.eventually (gt_mem_nhds hε)]
    with j hj hje
  intro N hN β w hw a e d m hm hm1 hd hp V hV Z ι s l c b hZ hs hb hl' hk hc hrow O hr
  obtain ⟨z,hz,he'⟩ := fieldProducts_sign Z s l c b hA hR hk hc hrow hm hm1 hd hZ hs hb hl'
    hN β hw hj hp q hC hr hV
  exact ⟨z,hz,he'.trans_lt hje⟩

end
end Paper.Reflection
