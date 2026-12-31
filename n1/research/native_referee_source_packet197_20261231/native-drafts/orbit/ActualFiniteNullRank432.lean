import ActualFiniteNullWindow432
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Exact finite-weight lower and upper null dimension closure
once the actual filtered donor residuals and actual reflected
short rows have been registered on the same measured coordinate
carrier. The free kernel is the exact free radial/profile kernel,
not a guessed interacting EOM. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Filter
open scoped Topology BigOperators
noncomputable section

/-- For a physical finite reference null subspace, actual measured
donors already proved null and independent give the lower rank. -/
theorem actualNullLowerRank {d : ℕ} {W : Type}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : Submodule ℂ W) (D : Fin d → W)
    (hN : ∀ i,D i∈N) (hD : LinearIndependent ℂ D) :
    d≤Module.finrank ℂ N := by
  let E (i : Fin d) : N := ⟨D i,hN i⟩
  have hli : LinearIndependent ℂ E := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination] at hD ⊢
    intro a b hab
    apply hD
    have h := congrArg (fun x : N => (x:W)) hab
    simpa [Fintype.linearCombination_apply,E] using h
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Upper dimension test: each physical normalized null limit has
an actual same-law reflected short row sequence, and its free
limit vanishes on every fixed detector. The supplied free kernel
equivalence is precisely the radial derivative/profile kernel
computed on the FULL finite weight, not a pointwise field quotient. -/
theorem actualShortNullUpper {d : ℕ} {Test : Type}
    (N N0 : Submodule ℂ (Fin d → ℂ))
    (free : Test → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (kernel : ∀ v, v∈N0 ↔ ∀ j, free j v=0)
    (short : ℕ → Test → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (rows : ∀ j i, Tendsto (fun q=>short q j (Pi.single i 1)) atTop
      (𝓝 (free j (Pi.single i 1))))
    (physical : ∀ v∈N, ∃ a : ℕ → Fin d → ℂ,
      Tendsto a atTop (𝓝 v) ∧
      ∀ j, ∀ᶠ q in atTop, short q j (a q)=0) :
    N≤N0 := by
  intro v hv
  apply (kernel v).2
  intro j
  obtain ⟨a,ha,hzero⟩ := physical v hv
  have hl := actualFiniteRowLimit (fun q=>short q j) a (free j) v ha (rows j)
  have hz : Tendsto (fun q=>short q j (a q)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero j).symm
  exact tendsto_nhds_unique hl hz

/-- The exact full finite-weight null rank follows from the two
separate physically justified operands, actual lower filtered EOM
and actual short-distance upper test. This is the rank comparison
at a finite reference limit, not a proof of the varying family of
subspaces converging without the source compactness argument. -/
theorem actualFiniteNullRankExact {d ν : ℕ} {Test : Type}
    (N N0 : Submodule ℂ (Fin d → ℂ))
    (νrank : Module.finrank ℂ N0=ν)
    (D : Fin ν → Fin d → ℂ) (hD : ∀ i,D i∈N)
    (P : (Fin d → ℂ) →ₗ[ℂ] (Fin ν → ℂ))
    (A : (Fin ν → ℂ) →ₗ[ℂ] (Fin ν → ℂ))
    (hA : ∀ i,A (Pi.single i 1)=P (D i))
    (hsmall : ∀ a, ‖A a-a‖≤(1/2:ℝ)*‖a‖)
    (free : Test → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (kernel : ∀ v, v∈N0 ↔ ∀ j, free j v=0)
    (short : ℕ → Test → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (rows : ∀ j i, Tendsto (fun q=>short q j (Pi.single i 1)) atTop
      (𝓝 (free j (Pi.single i 1))))
    (physical : ∀ v∈N, ∃ a : ℕ → Fin d → ℂ,
      Tendsto a atTop (𝓝 v) ∧
      ∀ j, ∀ᶠ q in atTop, short q j (a q)=0) :
    N=N0 := by
  apply Submodule.eq_of_le_of_finrank_le
    (actualShortNullUpper N N0 free kernel short rows physical)
  rw [νrank]
  exact actualNullLowerRank N D hD (actualDonorIndependence P D A hA hsmall)

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualNullLowerRank
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualShortNullUpper
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualFiniteNullRankExact
