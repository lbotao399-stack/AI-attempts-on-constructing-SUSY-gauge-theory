import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval

/-! Persistence of a negative subspace for a norm-continuous family of endomorphisms. -/

open Filter Set Metric
open scoped Topology
namespace D10Review

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {X : Type*} [TopologicalSpace X]

private theorem re_inner_normalize (A : V →L[ℂ] V) (x : V) (r : ℝ) :
    (@inner ℂ V _ ((r : ℂ) • x) (A ((r : ℂ) • x))).re =
      r * (r * (@inner ℂ V _ x (A x)).re) := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

variable [FiniteDimensional ℂ V]

/-- Negativity on every nonzero vector of a fixed subspace persists locally. Compactness of the
unit sphere in the subspace is the finite-dimensional input. No spectral continuity is assumed. -/
theorem eventually_strictly_negative_on (A : X → V →L[ℂ] V) (hA : Continuous A)
    (a : X) (W : Submodule ℂ V)
    (hW : ∀ x ∈ W, x ≠ 0 → (@inner ℂ V _ x ((A a) x)).re < 0) :
    ∀ᶠ b in 𝓝 a, ∀ x ∈ W, x ≠ 0 → (@inner ℂ V _ x ((A b) x)).re < 0 := by
  let _ : ProperSpace W := FiniteDimensional.proper ℂ W
  let K : Set V := ((↑) : W → V) '' sphere 0 1
  have hK : IsCompact K := (isCompact_sphere (0 : W) 1).image continuous_subtype_val
  let f : X × V → ℝ := fun p => (@inner ℂ V _ p.2 ((A p.1) p.2)).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_snd.inner ((hA.comp continuous_fst).clm_apply continuous_snd))
  have hprod : ({a} : Set X) ×ˢ K ⊆ f ⁻¹' Iio 0 := by
    rintro ⟨b,x⟩ ⟨(rfl : b = a), hxK⟩
    obtain ⟨w, hw, rfl⟩ := hxK
    have hnorm : ‖(w : V)‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    exact hW w w.property (fun hz => by simp [hz] at hnorm)
  obtain ⟨u,v,hu,_,hau,hKv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_Iio.preimage hf) hprod
  refine eventually_of_mem (hu.mem_nhds (singleton_subset_iff.mp hau)) ?_
  intro b hb x hx hne
  let r := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hne)
  have hyK : (r : ℂ) • x ∈ K := by
    refine ⟨⟨_, W.smul_mem _ hx⟩, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
    simpa [r] using norm_smul_inv_norm (𝕜 := ℂ) hne
  have hy : (@inner ℂ V _ ((r : ℂ) • x) (A b ((r : ℂ) • x))).re < 0 :=
    huv (mk_mem_prod hb (hKv hyK))
  rw [re_inner_normalize] at hy
  by_contra! hnonneg
  exact hy.not_ge (mul_nonneg hr.le (mul_nonneg hr.le hnonneg))

end D10Review

#print axioms D10Review.eventually_strictly_negative_on
