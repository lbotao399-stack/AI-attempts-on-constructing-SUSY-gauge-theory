import D4Bridge.AdditiveOrbit

/-! A countable cover by finite-dimensional field spaces collapses to one space by testing in a Hausdorff product. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {T : ℂ → Module.End ℂ V} (tz : T 0 = 1) (ta : ∀ z w, T (z+w) = T z * T w)

variable {I : Type} {M : V →ₗ[ℂ] (I → ℂ)} (inj : Function.Injective M)

include inj tz ta in
theorem measured_finite (v : V) (h : Continuous (fun z => M (T z v)))
    (P : ℕ → Submodule ℂ V) (d : ∀ n, FiniteDimensional ℂ (P n)) (m : ∀ z, ∃ n, T z v ∈ P n) :
    ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ ∀ z, T z v ∈ S := by
  let K (n : ℕ) : Set ℂ := {z | M (T z v) ∈ (P n).map M}
  have cl (n : ℕ) : IsClosed (K n) := by
    letI := d n
    exact (Submodule.closed_of_finiteDimensional ((P n).map M)).preimage h
  have hit : ⋃ n, K n = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨n,r⟩ := m z
    exact mem_iUnion.mpr ⟨n,⟨_,r,rfl⟩⟩
  obtain ⟨n,k⟩ := nonempty_interior_of_iUnion_of_closed cl hit
  letI := d n
  refine ⟨P n,d n,open_orbit_span tz ta isOpen_interior k v (P n) ?_⟩
  intro z hz
  obtain ⟨u,hu,e⟩ := (show z ∈ K n from interior_subset hz)
  exact inj e ▸ hu

include inj in
theorem measured_continuous (v : V) (h : Continuous (fun z => M (T z v)))
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] (m : ∀ z, T z v ∈ S)
    (p : Module.Dual ℂ V) : Continuous fun z => p (T z v) := by
  obtain ⟨L,e⟩ := M.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let f : ℂ → S.map M := fun z => ⟨M (T z v),_,m z,rfl⟩
  have k : Continuous f := h.subtype_mk _
  have t := (p.comp (L.comp (S.map M).subtype)).continuous_of_finiteDimensional.comp k
  have eq (x : V) : L (M x) = x := LinearMap.congr_fun e x
  change Continuous (fun z => p (L (M (T z v)))) at t
  simpa only [eq] using t

#print axioms XuGap.NativeSchwartz.measured_finite
#print axioms XuGap.NativeSchwartz.measured_continuous
end XuGap.NativeSchwartz
