import SmrLimit
import AvgClaim
import SchwartzKernel.Leaves

/-!
# The average pairing for two arbitrary Schwartz functions on the product spaces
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

variable {D : Decomposition T}

theorem approximate {v : T.H} {w : ∀ x, (D.F x).H} (h : Smear D v w) : Approx D v w := by
  obtain ⟨k,V,P,Φ,Ψ,p,q,r,s⟩ := h
  obtain ⟨u,c,l⟩ := mem_closure_iff_seq_limit.mp (SchwartzKernel.productsDense k P)
  choose X b g using fun n => combo_of_span V (c n)
  refine ⟨X,b,?_,?_⟩
  · rw [← r]
    exact ((Φ.continuous.tendsto _).comp l).congr fun n => g n (whole T) _ p
  · filter_upwards [q] with x a
    rw [← s]
    exact (((Ψ x).continuous.tendsto _).comp l).congr fun n => g n (D.F x) _ a

theorem pairing : PairingClaim := by
  intro T D h a f v z w y u b
  exact pair_limit h a f (approximate u) (approximate b)

theorem vacuum_approx : Approx D (T.Ω : T.H) (fun x => ((D.F x).Ω : (D.F x).H)) := by
  let e : Combo T := Finsupp.single [] 1
  have e₀ : e ∈ cpt T := Finsupp.single_mem_supported ℂ _ (by intro p hp; simp at hp)
  have g (F : Sector T) : pkt F e = (F.Ω : F.H) := by simp [pkt,e,vec_single,LatticeDag.Sectors.word]
  refine ⟨fun _ => e,fun _ => e₀,?_,?_⟩
  · simp only [g]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun x => by simp only [g]; exact tendsto_const_nhds

#print axioms ReconstructedSectors.approximate
#print axioms ReconstructedSectors.pairing
#print axioms ReconstructedSectors.vacuum_approx
end ReconstructedSectors
