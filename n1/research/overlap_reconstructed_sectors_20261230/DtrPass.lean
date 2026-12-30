import DtrBounds
import DtrSum

/-!
# Uniform subevent control gives pointwise recovery at every accuracy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

variable {C : Central T} {A : Set (Sample T)} {r : A → C.Λ → (T.L × ℂ) →ₗ[ℂ] ℂ}

theorem recover (a : EventTable C r) {m : ℕ} {b : Fin m → T.L × ℂ} {z : Fin m → ℂ}
    {k : ℕ} (tests : LocalTests C A b z k) :
    ∀ᵐ x ∂C.μ, ∃ (s : Finset A) (c : ↥s → ℂ), ∀ v,
      ‖decode (C := C) s c r x (b v) - z v‖ ≤ tolerance k + tolerance k := by
  letI := C.prob
  obtain ⟨I,hI,E,S,w,e,u,p⟩ := tests
  letI := hI
  have t : ∀ᵐ x ∂C.μ, ∀ i, x ∈ E i → ∀ v,
      ‖decode (C := C) (S i) (w i) r x (b v) - z v‖ ≤ tolerance k + tolerance k := by
    rw [ae_all_iff]
    intro i
    rw [← ae_restrict_iff' (e i), ae_all_iff]
    intro v
    obtain ⟨h,f⟩ := local_formula a (S i) (w i) (b v) (z v)
    apply complex_bound h (e i)
    intro D d s
    rw [f D d]
    exact p i D d s v
  filter_upwards [u,t] with x hx g
  obtain ⟨i,hi⟩ := hx
  exact ⟨S i,w i, g i hi⟩

theorem determine {W : Type} [AddCommGroup W] [Module ℂ W] {m : ℕ}
    (b : Basis (Fin m) ℂ W) (f : ℕ → W →ₗ[ℂ] ℂ) (z : W →ₗ[ℂ] ℂ)
    (h : ∀ k v, ‖f k (b v) - z (b v)‖ ≤ tolerance k + tolerance k)
    (v : W) (w : ∀ k, f k v = 0) : z v = 0 := by
  have q : Tendsto tolerance atTop (𝓝 0) := by
    simpa only [tolerance, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have r (i : Fin m) : Tendsto (fun k => f k (b i)) atTop (𝓝 (z (b i))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => h k i) (by simpa using q.add q)
  have t : Tendsto (fun k => f k v) atTop (𝓝 (z v)) := by
    have exp (g : W →ₗ[ℂ] ℂ) : g v = ∑ i, b.repr v i • g (b i) := by
      conv_lhs => rw [← b.sum_repr v,map_sum]
      simp only [map_smul]
    simp_rw [exp]
    exact tendsto_finset_sum _ fun i _ => (r i).const_smul _
  simp_rw [w] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

#print axioms SourcedLimits.recover
#print axioms SourcedLimits.determine
end SourcedLimits
