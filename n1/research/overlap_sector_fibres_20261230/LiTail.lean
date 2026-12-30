import LiBoolean

/-!
# Every finite remainder in a disjoint family is an event projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)} {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
    {μ : Measure X} {P : Set X → S} {A B : Set X}

variable {ι : Type} {E : ι → Set X}

theorem difference (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (a : NullMeasurableSet A μ) (d : NullMeasurableSet B μ)
    (m : μ (B \ A) = 0) : P (A \ B) = P A - P B := by
  have n : P A * P B = P B := by
    rw [← intersection s b r p a d,Set.inter_comm,intersection s b r p d a]
    exact (subset_iff s b r p d a).mpr m
  change P (A ∩ Bᶜ) = _
  rw [intersection s b r p a d.compl,complement s b r p d,mul_sub,mul_one,n]

theorem remainder [Countable ι] (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (p : Events T g μ P) (d : ∀ i, NullMeasurableSet (E i) μ)
    (m : ∀ i j, i ≠ j → μ (E i ∩ E j) = 0) (t : Finset ι) :
    ∃ D, NullMeasurableSet D μ ∧ P D = P (⋃ i, E i) - ∑ i ∈ t, P (E i) ∧
      ∀ i ∉ t, μ (E i \ D) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨_,.iUnion d,by rw [Finset.sum_empty,sub_zero],fun i _ => ?_⟩
    rw [Set.diff_eq_empty.mpr (Set.subset_iUnion E i),measure_empty]
  | @insert i t n ih =>
    obtain ⟨D,a,y,z⟩ := ih
    refine ⟨_,a.diff (d i),?_,?_⟩
    · rw [difference s b r p a (d i) (z _ n),y,Finset.sum_insert n,sub_sub,add_comm]
    · intro j q
      have v : j ≠ i ∧ j ∉ t := by simpa using q
      refine measure_mono_null ?_ (measure_union_null (z j v.2) (m j i v.1))
      intro x k
      by_cases w : x ∈ E i
      · exact Or.inr ⟨k.1,w⟩
      · exact Or.inl ⟨k.1,fun f => k.2 ⟨f,w⟩⟩

#print axioms SectorLInfinity.difference
#print axioms SectorLInfinity.remainder
end SectorLInfinity
