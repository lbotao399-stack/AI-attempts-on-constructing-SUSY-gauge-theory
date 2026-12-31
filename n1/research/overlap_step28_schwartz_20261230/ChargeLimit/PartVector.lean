import ChargeLimit.PartBound

/-! Every subensemble is represented by a translation-fixed vector
on the original cyclic Hilbert space. A domain premise is required
only to conclude that this vector lies in the field domain. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Realization
variable {S : Type} [MeasurableSpace S] {P : Measure S}
    {M : S → Word → ℂ} {m : Word → ℂ} {K : MatrixEntry}

lemma Space.represent (R : Space K) (a : Formal →ₗ[ℂ] ℂ)
    (ha : ∀ v, ‖a v‖ ≤ ‖R.embed v‖) : ∃ y : R.H, ∀ v, ⟪y,R.embed v⟫_ℂ = a v := by
  let g := a.comp R.lift
  have hc (v : R.domain) : ‖g v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    exact (ha _).trans_eq (congrArg (fun w : R.domain => ‖w‖) (R.lift_spec v))
  have hd : DenseRange R.domain.subtypeL := R.total.mono fun x hx => ⟨⟨x,hx⟩,rfl⟩
  let G := g.mkContinuous 1 hc
  refine ⟨(InnerProductSpace.toDual ℂ R.H).symm (G.extend R.domain.subtypeL),fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have he : G.extend R.domain.subtypeL (R.embed v) = G (R.vector v) :=
    G.extend_eq hd R.domain.subtypeₗᵢ.isometry.isUniformInducing (R.vector v)
  rw [he]
  change a (R.lift (R.vector v)) = a v
  rw [← sub_eq_zero,← map_sub]
  apply norm_le_zero_iff.mp
  refine (ha _).trans ?_
  rw [map_sub,← R.vector_val (R.lift _),R.lift_spec,R.vector_val,sub_self,norm_zero]

lemma InvariantState.difference (h : InvariantState m) {d : Formal} (hd : d ∈ differences) :
    readSum m d = 0 := by
  have ht := h.bound d hd
  rw [sub_self,square] at ht
  have hz : gram (entry m) 0 0 = 0 := by simp [gram]
  rw [hz,Complex.zero_re] at ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))

theorem WordMean.part_vector [IsProbabilityMeasure P] {T : QuantumTheory}
    (W : SectorBase T) (h : WordMean P M (vacuumNumber (kinBase W)))
    (hs : ∀ᵐ s ∂P, InvariantState (M s)) (A : Set S) :
    ∃ y : Vacua.Fixed W, (A = Set.univ → (y:T.H) = T.vacuum) ∧ ∀ v : Formal,
      (∫ s in A, readSum (M s) v ∂P) = ⟪(y:T.H),evaluation (kinBase W) v⟫_ℂ := by
  let R := space W
  have hb (v : Formal) : ‖h.part A v‖ ≤ ‖R.embed v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (h.part_bound hs A v).trans_eq (square_eval W v)
  obtain ⟨y,hy⟩ := R.represent _ hb
  have hf : y ∈ R.movedᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨d,hd,rfl⟩
    rw [← star_inner_eq,hy,show h.part A d = 0 from
      integral_eq_zero_of_ae ((ae_restrict_of_ae hs).mono fun _ g => g.difference hd),star_zero]
  have hu : y ∈ Vacua.Fixed W := by
    intro a
    exact (intertwine W (Realization.invariant (kinBase W)) a 1 y).symm.trans
      ((R.fixed_iff (Realization.invariant (kinBase W)) y).mp hf a)
  refine ⟨⟨y,hu⟩,?_,fun v => (hy v).symm⟩
  intro he
  apply (total W).eq_of_inner_left ℂ
  intro v
  change ⟪y,R.embed v⟫_ℂ = _
  have hv : evaluation (kinBase W) (ket []) = T.vacuum := evaluation_ket _ _
  rw [hy,he,← hv]
  change (∫ s in Set.univ, readSum (M s) v ∂P) =
    ⟪evaluation (kinBase W) (ket []),evaluation (kinBase W) v⟫_ℂ
  rw [setIntegral_univ,(h.read v).mean,read_gram,pairing]

end ChargeLimit.GNS
