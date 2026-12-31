import HspBound

/-!
# Simultaneous approximation of finite sums of words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem approx_sum {ι : Type} [Fintype ι] (x : ι → T.H) (y : ∀ _i : ι, ∀ a, (D.F a).H)
    (p : ∀ i, Approx D (x i) (y i)) :
    Approx D (∑ i, x i) (fun a => ∑ i, y i a) := by
  classical
  choose X c h k using p
  refine ⟨fun n => ∑ i, X i n,fun n => (cpt T).sum_mem (fun i _ => c i n),?_,?_⟩
  · simp only [pkt,map_sum,Submodule.coe_sum]
    exact tendsto_finset_sum _ (fun i _ => h i)
  have q := ae_all_iff.mpr k
  filter_upwards [q] with a ha
  simp only [pkt,map_sum,Submodule.coe_sum]
  exact tendsto_finset_sum _ (fun i _ => ha i)

#print axioms SectorMoments.approx_sum
end SectorMoments
