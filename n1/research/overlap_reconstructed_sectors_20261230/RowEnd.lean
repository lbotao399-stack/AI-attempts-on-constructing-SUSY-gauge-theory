import RowDetect

/-!
# A finite scalar test in each filtered dimension is equivalent to the almost-everywhere condition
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
namespace ReconstructedSectors
variable {T : Theory}

theorem mass_continuous : Continuous smearMass := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  exact (SchwartzMap.integralCLM ℂ (volume : Measure E4) (V := ℂ)).continuous

theorem identifies {F : Sector T} (h : LabelSpaces T) (f : Fields F.theory)
    {D : Set (Combo T)} (d : DenseRange (fun X : D => pkt F X.val))
    {A : Set Test} (t : Dense A) (n : NoNumber F.theory) :
    Separates T (fun j : ↥(A ×ˢ (D ×ˢ D)) => sampleValue F j.val) := by
  refine (finite_iff h _).mpr fun V c e => n V c ?_
  intro u v
  apply Subtype.ext
  have cf : Continuous fun y => (F.field V y v : F.H) := by
    simpa [PoincareRep.energy] using field_cont f V 0 v
  have cg : Continuous fun y => (c * smearMass y) • (v : F.H) :=
    (continuous_const.mul mass_continuous).smul continuous_const
  refine congrFun (Continuous.ext_on t cf cg ?_) u
  intro y hy
  have i : F.field V y v = (c * smearMass y) • v := by
    apply scalar_domain f d
    intro X Y
    let j : ↥(A ×ˢ (D ×ˢ D)) := ⟨(y,X.val,Y.val),hy,X.property,Y.property⟩
    exact (vanishing_row F V c j.val).mp (e j)
  exact congrArg (fun z : F.U.smooth => (z : F.H)) i

theorem scalar_criterion : ScalarClaim := by
  intro T h u C F f
  constructor
  · rintro ⟨A,c,m,r,a,b⟩
    have e := table_unique h c a (samples_table u f m)
    filter_upwards [b,e] with x k z
    apply detects (F := F x) (A := A) h
    have d : (fun j => r j x) = (fun j : A => sampleValue (F x) j.val) := funext z
    rwa [← d]
  intro n
  obtain ⟨A,m,c,t⟩ := dense_part compact_separable
  obtain ⟨D,cD,s,d⟩ := sample_family h
  let E := A ×ˢ (D ×ˢ D)
  have e : ∀ j ∈ E, CompactSample j := fun _ hj => ⟨m hj.1,s hj.2.1,s hj.2.2⟩
  refine ⟨E,c.prod (cD.prod cD),e,_,samples_table u f e,?_⟩
  filter_upwards [n,f.fields] with x a b
  exact identifies h b (d (F x) b) (test_dense t) a

#print axioms ReconstructedSectors.mass_continuous
#print axioms ReconstructedSectors.identifies
#print axioms ReconstructedSectors.scalar_criterion
end ReconstructedSectors
