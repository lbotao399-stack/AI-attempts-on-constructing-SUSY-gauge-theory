import SmrLimit
import ClkClaim
import Recon.Proof.StateCell

/-!
# Central projections between two finite sums of word vectors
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

variable {C : Central T} {F : C.Λ → Sector T} {E : Set C.Λ}

theorem event_word (h : Fields T) (u : MeasurableSet E) (l l' : List (T.L × Test)) :
    ⟪(T.Ω : T.H), C.R E (LatticeDag.Sectors.word (whole T) (adj T l' ++ l) : T.H)⟫_ℂ =
    ⟪(LatticeDag.Sectors.word (whole T) l' : T.H),
      C.R E (LatticeDag.Sectors.word (whole T) l : T.H)⟫_ℂ := by
  rw [Recon.Fib.word_app,res_prod C u]
  exact (Recon.Fib.adj_prod h l' (C.res u (LatticeDag.Sectors.word (whole T) l))).symm

theorem event_pkt (h : Fields T) (f : Fibres C F) (u : MeasurableSet E)
    {X Y : Combo T} (p : X ∈ cpt T) (q : Y ∈ cpt T) :
    ∫ x in E, ⟪pkt (F x) X,pkt (F x) Y⟫_ℂ ∂C.μ =
      ⟪(pkt (whole T) X : T.H),C.R E (pkt (whole T) Y)⟫_ℂ := by
  have c {l l'} (hl : l ∈ Y.support) (hl' : l' ∈ X.support) :
      ∀ j ∈ adj T l' ++ l, HasCompactSupport j.2 := by
    intro j hj
    rcases List.mem_append.mp hj with a | b
    · exact adj_cpt (fun t ht => p hl' t ht) j a
    · exact q hl j b
  have e : (fun x => ⟪pkt (F x) X,pkt (F x) Y⟫_ℂ) =ᵐ[C.μ.restrict E]
      fun x => ∑ l ∈ Y.support, ∑ l' ∈ X.support,
        (conj (X l') * Y l) * vev (F x).theory (adj T l' ++ l) := by
    filter_upwards [ae_restrict_of_ae f.fields] with x b
    rw [pkt,pkt,inner_vec]
    simp only [inner_word (F x) b]
  have j : ∀ l ∈ Y.support, ∀ l' ∈ X.support, Integrable (fun x =>
      (conj (X l') * Y l) * vev (F x).theory (adj T l' ++ l)) (C.μ.restrict E) :=
    fun l hl l' hl' => ((f.value _ (c hl hl')).1.const_mul _).restrict
  rw [integral_congr_ae e,integral_finset_sum _ (fun l hl => integrable_finset_sum _ (j l hl))]
  simp only [pkt,vec,Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,
    Submodule.coe_smul,map_sum,map_smul,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finset_sum _ (j l hl)]
  refine Finset.sum_congr rfl fun l' hl' => ?_
  rw [integral_const_mul,(f.value _ (c hl hl')).2 E u,event_word h u]
  ring

#print axioms ReconstructedSectors.event_word
#print axioms ReconstructedSectors.event_pkt
end ReconstructedSectors
