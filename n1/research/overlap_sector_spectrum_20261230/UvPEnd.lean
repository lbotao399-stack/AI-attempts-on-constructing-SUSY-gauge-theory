import UvPRead

/-!
# A common subsequence of continuous spectral values from scalar UV tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open CyclicSpectrum SectorHeat
namespace PolynomialHeat
variable {T : Theory}

theorem test : TestClaim := by
  intro T X t m S g μ U s a k r u E p A
  haveI := r.2.1
  obtain ⟨Z,l⟩ := SectorLimit.lift_exists s a p A.2
  have j : Z ∈ S := by
    obtain ⟨z,_,_,b,_⟩ := l
    exact (k Z).mpr b.1
  exact ⟨⟨Z,j⟩,⟨l,reading s u p l⟩,fun _ v => Subtype.ext (SectorLimit.lift_only s v.1 l)⟩

theorem limits : LimitClaim := by
  intro T X I t m count S g μ U s d k r u E p B a ha A z uv
  choose Z l using fun i q => (test g μ U s d k r u E p (A i q)).exists
  let Y := fun i q => ((A i q).val T.Ω : T.H)
  obtain ⟨σ,j,y⟩ := SectorHeat.joint g μ U r u B a ha Y z uv
  refine ⟨Z,σ,j,fun i q => (l i q).1,
    fun i => ⟨Y i,uv i,fun q => (l i q).2.symm⟩,?_⟩
  have w : ∀ᵐ x ∂μ, ∀ i q, coefficient (T := T) U (Y i q) x = g (Z i q) x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => (l i q).2
  filter_upwards [y,w] with x h e
  exact fun i => (h i).congr' (Eventually.of_forall fun q => e i (σ q))

#print axioms PolynomialHeat.test
#print axioms PolynomialHeat.limits
end PolynomialHeat
