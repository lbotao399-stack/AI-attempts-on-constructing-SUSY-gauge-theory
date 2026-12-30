import RowFinite
import ClkEnd

/-!
# The scalar coefficients of a central resolution give an event table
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

def sampleValue (F : Sector T) (j : Sample T) : (T.L × ℂ) →ₗ[ℂ] ℂ where
  toFun b := ⟪pkt F j.2.1,(F.field b.1 j.1 (vec F j.2.2) : F.H)⟫_ℂ -
    (b.2 * smearMass j.1) * ⟪pkt F j.2.1,pkt F j.2.2⟫_ℂ
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,Submodule.coe_add,
      inner_add_right,add_mul]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,Submodule.coe_smul,
      inner_smul_right,RingHom.id_apply,smul_eq_mul]
    ring

theorem sample_apply (F : Sector T) (j : Sample T) (b : T.L × ℂ) :
    sampleValue F j b = ⟪pkt F j.2.1,pkt F (op b.1 j.1 j.2.2)⟫_ℂ -
      (b.2 * smearMass j.1) * ⟪pkt F j.2.1,pkt F j.2.2⟫_ℂ := by
  simp only [pkt,vec_op]
  rfl

variable {C : Central T} {F : C.Λ → Sector T} {A : Set (Sample T)}

theorem samples_table (h : Fields T) (f : Fibres C F) (m : ∀ j ∈ A, CompactSample j) :
    EventTable C (fun (j : A) x => sampleValue (F x) j.val) := by
  intro j b
  obtain ⟨t,a,u⟩ := m j j.property
  let Y := op b.1 j.val.1 j.val.2.2
  have y : Y ∈ cpt T := op_mem t u
  have i : Integrable (fun x => ⟪pkt (F x) j.val.2.1,pkt (F x) Y⟫_ℂ) C.μ :=
    (average h (fibre_average f) f.fields y a).1
  have k : Integrable (fun x => ⟪pkt (F x) j.val.2.1,pkt (F x) j.val.2.2⟫_ℂ) C.μ :=
    (average h (fibre_average f) f.fields u a).1
  simp only [sample_apply]
  refine ⟨i.sub (k.const_mul _),fun E e => ?_⟩
  rw [integral_sub i.integrableOn ((k.const_mul _).integrableOn),integral_const_mul,
    event_pkt h f e a y,event_pkt h f e a u,eventValue]
  simp only [Y,pkt]
  rw [vec_op (whole T)]

#print axioms ReconstructedSectors.sampleValue
#print axioms ReconstructedSectors.sample_apply
#print axioms ReconstructedSectors.samples_table
end ReconstructedSectors
