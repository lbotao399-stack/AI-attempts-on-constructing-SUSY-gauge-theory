import XuGap.OriginalU05ActualRatioRecursion851
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Algebra.Module.Cardinality
open Set Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05RatioShiftLimit851
    (A B : ℝ) (hAB : A < B) (S : Set ℝ) (bad : Set ℝ) (hbad : bad.Finite)
    (N D Nold Dold f : ℝ → ℝ) (Nn Dn Non Don fn : ℕ → ℝ → ℝ)
    (rNew rOld : ℝ → ℝ)
    (hN : TendstoUniformlyOn Nn N atTop (Icc A B))
    (hD : TendstoUniformlyOn Dn D atTop (Icc A B))
    (hNo : TendstoUniformlyOn Non Nold atTop S)
    (hDo : TendstoUniformlyOn Don Dold atTop S)
    (hcoN : ContinuousOn Nold S) (hcoD : ContinuousOn Dold S)
    (hf : ∀ x ∈ Icc A B, f x ∈ S ∧ Tendsto (fun n => fn n x) atTop (𝓝[S] (f x)))
    (hcR : ContinuousOn rNew (Icc A B))
    (hcO : ContinuousOn (fun x => rOld (f x)) (Icc A B))
    (hgood : ∀ x ∈ Icc A B, x ∉ bad →
      D x ≠ 0 ∧ Dold (f x) ≠ 0 ∧ rNew x = N x/D x ∧ rOld (f x) = Nold (f x)/Dold (f x))
    (hSame : ∀ n x, x ∈ Icc A B → Dn n x ≠ 0 → Don n (fn n x) ≠ 0 →
      Nn n x / Dn n x = Non n (fn n x) / Don n (fn n x)) :
    ∀ x ∈ Icc A B, rNew x = rOld (f x) := by
  let G := Icc A B \ bad
  have hEq : EqOn rNew (fun x => rOld (f x)) G := by
    intro x hx
    obtain ⟨hDx,hDo',hrN,hrO⟩ := hgood x hx.1 hx.2
    have htN := hN.tendsto_at hx.1
    have htD := hD.tendsto_at hx.1
    have htof := hf x hx.1
    have htNo := hNo.tendsto_comp (hcoN (f x) htof.1) htof.2
    have htDo := hDo.tendsto_comp (hcoD (f x) htof.1) htof.2
    have hxD : ∀ᶠ n in atTop, Dn n x ≠ 0 := htD.eventually (isOpen_ne.mem_nhds hDx)
    have hxoD : ∀ᶠ n in atTop, Don n (fn n x) ≠ 0 := htDo.eventually (isOpen_ne.mem_nhds hDo')
    have heq : ∀ᶠ n in atTop, Nn n x / Dn n x = Non n (fn n x)/Don n (fn n x) := by
      filter_upwards [hxD,hxoD] with n hn hn'
      exact hSame n x hx.1 hn hn'
    change rNew x = rOld (f x)
    rw [hrN,hrO]
    exact tendsto_nhds_unique_of_eventuallyEq (htN.div htD hDx) (htNo.div htDo hDo') heq
  have hsub : G ⊆ Icc A B := diff_subset
  have hclosure : Icc A B ⊆ closure G := by
    have hDense : Dense badᶜ := hbad.countable.dense_compl ℝ
    have h1 := hDense.open_subset_closure_inter (isOpen_Ioo : IsOpen (Ioo A B))
    have h2 : closure (Ioo A B) ⊆ closure (Ioo A B ∩ badᶜ) :=
      (closure_mono h1).trans_eq (closure_closure)
    rw [closure_Ioo hAB.ne] at h2
    exact h2.trans (closure_mono (fun x hx => ⟨⟨hx.1.1.le,hx.1.2.le⟩,hx.2⟩))
  exact hEq.of_subset_closure hcR hcO hsub hclosure
#print axioms originalU05RatioShiftLimit851
end XuGap.NativeSchwartz
