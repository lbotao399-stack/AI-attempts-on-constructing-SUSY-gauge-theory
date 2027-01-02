import StripFieldEstimate
import StripMassResponse

/-! # Uniform sign criterion allowing polynomial original-law mass ratios

The logarithmic threshold absorbs the exponent of the mass ratio.
Neither law needs a slope hypothesis. Smallness of the signed residual
is an explicit assumption and is tested once for the full graded sum.
-/
namespace Paper.Reflection
open Occupied Filter
open scoped ComplexOrder Topology
noncomputable section
universe u
variable {N : ℕ+}

theorem fieldStrip_heat_rate {J D H : ℝ} {g r : ℕ}
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hH : H ≤ D*(N.val:ℝ)^r) (hn : 393372 ≤ N.val) :
    H * ((J * (N.val:ℝ)^g) * heatError N (g+r)) ≤ 393372 * (D*J) / (N.val:ℝ) := by
  have he : 0 ≤ heatError N (g+r) := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hc := sign_heat_error (g+r) (show 0 ≤ D*J/2 by positivity) hn
  refine (mul_le_mul_of_nonneg_right hH (by positivity)).trans ?_
  convert hc using 1
  · rfl
  · rw [pow_add]
    ring
  · ring

theorem gradedFieldProducts_strip_rate (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (hN : Even N.val)
    {ι : Type u} (Z : Matrix Field Field ℂ) (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ))
    {k e a d r : ℕ} {A R D m : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hk : ∀ i ∈ s, (l i).length ≤ k)
    (hc : ∀ U, ∑ i ∈ s, ‖c i U‖ ≤ A * (N.val:ℝ)^e)
    (hrow : ∀ z, ∑ i, ‖Z z i‖ ≤ R * (N.val:ℝ)^a)
    (hm : 0 < m) (hm1 : m ≤ 1) (hd : m⁻¹ ≤ (N.val:ℝ)^d)
    (hZ : ∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z z i = 0)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
    (hn : 393372 ≤ N.val) (hp : ((2*(e+(a+d)*k)+r+d+9:ℕ):ℝ) ≤ Real.log (N.val:ℝ))
    {u v : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let O := gradedFieldProductsPair (opposite N) Z s l c
    let V := massPartition (opposite N) (weightLaw (wilsonFamily N β hw))
    V m / V 0 ≤ D * (N.val:ℝ)^r →
    ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ ≤
      393372 * (D*(A*(12*R)^k)^2) / (N.val:ℝ) + fieldStripResidual β hw O m u v := by
  intro O V hV
  obtain ⟨z,hz,he⟩ := gradedFieldProducts_strip β hw Z s l c hN
    hA hR hk hc hrow hm hm1 hd hZ hs hl hp hu hv
  exact ⟨z,hz,he.trans (add_le_add
    (fieldStrip_heat_rate (g:=2*(e+(a+d)*k)) (sq_nonneg _) hD hV hn) le_rfl)⟩

theorem gradedFieldProducts_strip_uniform (n : ℕ → ℕ+)
    (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (k : ℕ) {A R D ε : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hD : 0 ≤ D) (hε : 0 < ε)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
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
      (∃ u v : ℂ, 0 ≤ u ∧ 0 ≤ v ∧ fieldStripResidual β hw O m u v ≤ δ j) →
      ∃ z : ℂ, 0 ≤ z ∧ ‖z - expectation β w O‖ < ε := by
  have hn' : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hh : Tendsto (fun j => 393372 * (D*(A*(12*R)^k)^2) / ((n j).val:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn'
  have he := hh.add hδ
  rw [zero_add] at he
  filter_upwards [hn.eventually (eventually_ge_atTop 393372),he.eventually (gt_mem_nhds hε)]
    with j hj hje
  intro N hN β w hw a e d r m hm hm1 hd hp V hV Z ι s l c hZ hs hl hk hc hrow O hr
  obtain ⟨u,v,hu,hv,hres⟩ := hr
  obtain ⟨z,hz,hb⟩ := gradedFieldProducts_strip_rate β hw hN Z s l c hA hR hD
    hk hc hrow hm hm1 hd hZ hs hl hj hp hu hv hV
  exact ⟨z,hz,hb.trans_lt ((add_le_add le_rfl hres).trans_lt hje)⟩

end
end Paper.Reflection
