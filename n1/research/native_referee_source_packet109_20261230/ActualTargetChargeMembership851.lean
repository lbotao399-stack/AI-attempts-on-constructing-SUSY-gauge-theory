import Mathlib

noncomputable section
open Filter
open scoped Topology

namespace ActualTargetChargeMembership851

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (D K : Submodule ℂ H)

/-- The literal Target charge codomain is the completed cyclic field carrier,
not the algebraic word span. From actual compact-word strong localized limits
and actual energy-graph approximation, restrict the existing charge without
postulating a new one. -/
theorem restrictedCharge (DK : Submodule ℂ D)
    (Q E : D →ₗ[ℂ] H) (C : ℝ)
    (closedK : IsClosed (K : Set H))
    (hbound : ∀ v : D, ‖Q v‖ ≤ C * ‖E v‖)
    (compactWord : DK → ℕ → D)
    (hgraph : ∀ x : DK, Tendsto (fun n => E (compactWord x n - (x : D))) atTop (𝓝 0))
    (localized : DK → ℕ → ℕ → H)
    (hlocal : ∀ x n m, localized x n m ∈ K)
    (hstrong : ∀ x n, Tendsto (localized x n) atTop (𝓝 (Q (compactWord x n)))) :
    ∃ QK : DK →ₗ[ℂ] K, ∀ x : DK, (QK x : H) = Q (x : D) := by
  have hc (x : DK) (n : ℕ) : Q (compactWord x n) ∈ K :=
    closedK.mem_of_tendsto (hstrong x n) (Eventually.of_forall (hlocal x n))
  have hmem (x : DK) : Q (x : D) ∈ K := by
    have hn : Tendsto (fun n => ‖E (compactWord x n - (x : D))‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (hgraph x)
    have hq : Tendsto (fun n => ‖Q (compactWord x n - (x : D))‖) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hbound _)
      have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
      simpa using hC.mul hn
    have ht : Tendsto (fun n => Q (compactWord x n)) atTop (𝓝 (Q (x : D))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [map_sub] using hq
    exact closedK.mem_of_tendsto ht (Eventually.of_forall (hc x))
  let q := Q.comp DK.subtype
  have hq : ∀ x : DK, q x ∈ K := hmem
  exact ⟨q.codRestrict K hq, fun _ => rfl⟩

/-- Both physical charge families are restricted by the same argument;
the localized approximations for the conjugate current need not be
adjoints of those for the complex-profile current. -/
theorem restrictedChargeFamily {I : Type*} (DK : Submodule ℂ D)
    (Q : I → D →ₗ[ℂ] H) (E : D →ₗ[ℂ] H) (C : ℝ)
    (closedK : IsClosed (K : Set H))
    (hbound : ∀ i v, ‖Q i v‖ ≤ C * ‖E v‖)
    (compactWord : DK → ℕ → D)
    (hgraph : ∀ x : DK, Tendsto (fun n => E (compactWord x n - (x : D))) atTop (𝓝 0))
    (localized : I → DK → ℕ → ℕ → H)
    (hlocal : ∀ i x n m, localized i x n m ∈ K)
    (hstrong : ∀ i x n, Tendsto (localized i x n) atTop (𝓝 (Q i (compactWord x n)))) :
    ∃ QK : I → DK →ₗ[ℂ] K, ∀ i x, (QK i x : H) = Q i (x : D) := by
  choose q hq using fun i => restrictedCharge D K DK (Q i) E C closedK
    (hbound i) compactWord hgraph (localized i) (hlocal i) (hstrong i)
  exact ⟨q, hq⟩

#print axioms restrictedCharge
#print axioms restrictedChargeFamily

end ActualTargetChargeMembership851
