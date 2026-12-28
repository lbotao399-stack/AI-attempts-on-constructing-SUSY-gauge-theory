import XuGap.LocalTransport

/-!
# Translations on the local algebras

Conjugate the commutant back to the original region. This needs
the full closed graphs because a commutant operator is not required
to preserve the smooth domain.
-/
noncomputable section
open Set ContinuousLinearMap
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {U V : H →L[ℂ] H}

theorem CoreField.map_graph (B C : CoreField D) (d : Dense (D : Set H))
    (h : ∀ x : D, (C.closure d).Rel (U x) (U (B.act x))) :
    ∀ u v, (B.closure d).Rel u v → (C.closure d).Rel (U u) (U v) := by
  have he := WithLp.prod_continuous_equiv 2 H H
  have hc : Continuous (graphAction U U) :=
    (WithLp.prod_continuous_equiv_symm 2 H H).comp
      ((U.continuous.comp he.fst).prodMk (U.continuous.comp he.snd))
  have hi : Set.MapsTo (graphAction U U) (LinearMap.range B.embed) C.relation := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hh : _root_.closure (LinearMap.range B.embed : Set (GraphSpace H)) ⊆
      graphAction U U ⁻¹' (C.relation : Set (GraphSpace H)) :=
    closure_minimal hi ((C.closure d).closed.preimage hc)
  exact fun u v huv => hh (show graphPair u v ∈ B.relation from huv)

variable [CompleteSpace H] {S : JointSpectrum H} {ι L : Type*}
  [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)
  {O : Set Momentum}

theorem JointSpectrum.transport_adjoint (S : JointSpectrum H) (x : Momentum) (U : H →L[ℂ] H) :
    adjoint (S.transport x U) = S.transport x (adjoint U) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right]
  change ⟪S.move x (U (S.move (-x) u)),v⟫_ℂ =
    ⟪u,S.move x (adjoint U (S.move (-x) v))⟫_ℂ
  rw [S.move_inner,← adjoint_inner_right, S.move_inner,neg_neg]

theorem ContinuumSector.graph_shift (x : Momentum) (B : CoreField S.resolution.smooth)
    (h : B ∈ X.fields.fields O) :
    ∃ C ∈ X.fields.fields (translated x O),
      (∀ u v, (B.closure S.resolution.dense).Rel u v →
        (C.closure S.resolution.dense).Rel (S.move x u) (S.move x v)) ∧
      (∀ u v, (C.closure S.resolution.dense).Rel u v →
        (B.closure S.resolution.dense).Rel (S.move (-x) u) (S.move (-x) v)) := by
  obtain ⟨i,f,hf,hs,rfl⟩ := h
  obtain ⟨g,hg,ht,he⟩ := translated_test x f hf
  refine ⟨X.fields.smear i g,⟨i,g,hg,fun _ hy => hs (ht hy),rfl⟩,?_,?_⟩
  · apply CoreField.map_graph
    intro u
    have h := (X.fields.smear i g).closure_act S.resolution.dense (S.translate x u)
    rw [X.smear_shift x i f g hf hg he] at h
    exact h
  · apply CoreField.map_graph
    intro u
    have h := (X.fields.smear i f).closure_act S.resolution.dense (S.translate (-x) u)
    have he' (y) : f (y + -x) = g y := by simpa using (he (y + -x)).symm
    rw [X.smear_shift (-x) i g f hg hf he'] at h
    exact h

theorem ContinuumSector.comm_back (x : Momentum)
    (h : GraphComm S.resolution.dense (X.fields.fields (translated x O)) U) :
    GraphComm S.resolution.dense (X.fields.fields O) (S.transport (-x) U) := by
  intro B hb
  obtain ⟨C,hc,ha,hb'⟩ := X.graph_shift x B hb
  have hh (W : H →L[ℂ] H)
      (hw : (C.closure S.resolution.dense).Stable W W) :
      (B.closure S.resolution.dense).Stable (S.transport (-x) W) (S.transport (-x) W) := by
    intro u v huv
    rw [S.transport_apply,neg_neg]
    exact hb' _ _ (hw _ _ (ha _ _ huv))
  rw [S.transport_adjoint]
  exact ⟨hh _ (h C hc).1,hh _ (h C hc).2⟩

theorem ContinuumSector.observe_shift (x : Momentum)
    (h : V ∈ X.fields.observations O) :
    S.transport x V ∈ X.fields.observations (translated x O) := by
  intro U hu v
  have he := h _ (X.comm_back x hu) (S.move (-x) v)
  rw [S.transport_apply,neg_neg,mul_apply,mul_apply,show S.move x (S.move (-x) v) = v by
    simpa using S.inverse_move (-x) v] at he
  change S.move x (V (S.move (-x) (U v))) = U (S.move x (V (S.move (-x) v)))
  rw [he,mul_apply,mul_apply,show ∀ w, S.move x (S.move (-x) w) = w from
    fun w => by simpa using S.inverse_move (-x) w]

theorem ContinuumSector.even_shift (x : Momentum) (h : EvenAt X.fields O V) :
    EvenAt X.fields (translated x O) (S.transport x V) := by
  refine even_iff_observed.mpr ⟨X.observe_shift x h.observed,?_⟩
  have hg := (even_iff_observed.mp h).2
  have hc (y : Momentum) (u : H) : X.fields.grade.sign (S.move y u) =
      S.move y (X.fields.grade.sign u) :=
    congrArg (fun A : H →L[ℂ] H => A u) (X.grading (splitPosition y)).eq
  intro u
  rw [S.transport_apply,mul_apply,mul_apply,mul_apply,mul_apply,
    ← hc (-x),hg,hc x]

#print axioms XuGap.CoreField.map_graph
#print axioms XuGap.JointSpectrum.transport_adjoint
#print axioms XuGap.ContinuumSector.graph_shift
#print axioms XuGap.ContinuumSector.comm_back
#print axioms XuGap.ContinuumSector.observe_shift
#print axioms XuGap.ContinuumSector.even_shift

end XuGap
