import WardDag.GroupFacts

open GoT Matrix Topology

noncomputable section

theorem GoT.WardProof.GroupFacts.emb : IsClosedEmbedding (Subtype.val : SL2 → M2) :=
  (isClosed_eq (continuous_id.matrix_det) continuous_const).isClosedEmbedding_subtypeVal

theorem GoT.WardProof.GroupFacts : GoT.Ward.GroupFacts := by
  refine ⟨?_, ?_, ?_⟩
  · refine { continuous_mul := ?_, continuous_inv := ?_ }
    · refine Continuous.subtype_mk (f := fun p : SL2 × SL2 => p.1.1 * p.2.1) ?_ _
      exact (continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)
    · refine Continuous.subtype_mk (f := fun p : SL2 => p.1.adjugate) ?_ _
      exact continuous_subtype_val.matrix_adjugate
  · haveI : LocallyCompactSpace M2 := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
    exact GoT.WardProof.GroupFacts.emb.locallyCompactSpace
  · haveI : SecondCountableTopology M2 := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
    exact GoT.WardProof.GroupFacts.emb.isEmbedding.secondCountableTopology
