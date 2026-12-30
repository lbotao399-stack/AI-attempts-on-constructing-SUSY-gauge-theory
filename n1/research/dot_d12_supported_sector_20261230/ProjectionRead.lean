import ProjectionSection

open Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace DotD12ProjectionRead
open DotD12Projection
variable {X K W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The projection norm identity for the normalized vacuum measure
gives its actual diagonal expectation read, because every original
diagonal projection is selfadjoint and idempotent. -/
theorem expectation_from_projection_norm (μ : Measure X) (P : Set X → K →L[ℂ] K)
    (ω : K) (hstar : ∀ s, MeasurableSet s → (P s).adjoint = P s)
    (hmul : ∀ s t, MeasurableSet s → MeasurableSet t → P s * P t = P (s ∩ t))
    (hn : ∀ s, MeasurableSet s → ‖P s ω‖ ^ 2 = μ.real s)
    (s : Set X) (hs : MeasurableSet s) :
    ⟪ω,P s ω⟫_ℂ = μ.real s := by
  have hh : ⟪P s ω,P s ω⟫_ℂ = ⟪ω,P s ω⟫_ℂ := by
    calc
      ⟪P s ω,P s ω⟫_ℂ = ⟪(P s).adjoint ω,P s ω⟫_ℂ := by rw [hstar s hs]
      _ = ⟪ω,P s (P s ω)⟫_ℂ := (P s).adjoint_inner_left (P s ω) ω
      _ = ⟪ω,P s ω⟫_ℂ := by
        change ⟪ω,(P s * P s) ω⟫_ℂ = _
        rw [hmul s s hs hs,inter_self]
  rw [← hh,inner_self_eq_norm_sq_to_K]
  change (↑‖P s ω‖ : ℂ) ^ 2 = (μ.real s : ℂ)
  exact_mod_cast hn s hs

/-- The actual indicator representation is a linear isometry,
constructed from the original projection read rather than assumed. -/
noncomputable def projectionIsometry (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K)
    (h : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] K :=
  { (projectionRead μ P ω).toLinearMap with
    norm_map' := projection_read_norm μ P ω h }

/-- The true original cyclic word's scalar coefficient can be read
against a dense span of projection vectors, using only countable/finite
measurable-set inner product reads. -/
theorem original_word_inner (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω v : K) (F : Lp ℂ 2 μ)
    (hgram : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (h : ∀ s : MSet X, ⟪P s ω,v⟫_ℂ = ⟪indicator μ s,F⟫_ℂ) :
    ∀ f, ⟪projectionRead μ P ω f,v⟫_ℂ = ⟪f,F⟫_ℂ := by
  intro f
  have hm : ∀ g ∈ Set.range (scalarWords μ), ⟪projectionRead μ P ω g,v⟫_ℂ = ⟪g,F⟫_ℂ := by
    rintro _ ⟨a,rfl⟩
    rw [projection_read_word μ P ω hgram]
    simp only [vacuumWords,scalarWords,Finsupp.linearCombination_apply,Finsupp.sum_inner,
      inner_smul_left,h]
  exact (scalar_words_dense μ).induction hm
    (isClosed_eq ((projectionRead μ P ω).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)) f

/-- An actual word norm and the projection coefficients determine
the word completely, not merely its projection upon an assumed range. -/
theorem original_word_read (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω v : K) (F : Lp ℂ 2 μ)
    (hgram : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (h : ∀ s : MSet X, ⟪P s ω,v⟫_ℂ = ⟪indicator μ s,F⟫_ℂ)
    (hn : ‖v‖ = ‖F‖) :
    projectionRead μ P ω F = v := by
  have hp := original_word_inner μ P ω v F hgram h F
  have hpn := congrArg (RCLike.re (K := ℂ)) hp
  rw [inner_self_eq_norm_sq] at hpn
  have hnorm := projection_read_norm μ P ω hgram F
  have hsq : ‖projectionRead μ P ω F - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),hpn,hnorm,hn]
    ring
  have hz := sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- The source's dense cyclic orbit carries the actual scalar
projection representation onto the whole original ground space. -/
theorem projection_onto (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K) (eval : W → K) (F : W → Lp ℂ 2 μ)
    (hd : DenseRange eval)
    (hgram : ∀ s t : MSet X, ⟪P s ω,P t ω⟫_ℂ = ⟪indicator μ s,indicator μ t⟫_ℂ)
    (h : ∀ a (s : MSet X), ⟪P s ω,eval a⟫_ℂ = ⟪indicator μ s,F a⟫_ℂ)
    (hn : ∀ a, ‖eval a‖ = ‖F a‖) :
    Function.Surjective (projectionIsometry μ P ω hgram) := by
  let L := projectionIsometry μ P ω hgram
  have hr : Set.range eval ⊆ Set.range L := by
    rintro _ ⟨a,rfl⟩
    exact ⟨F a,original_word_read μ P ω _ _ hgram (h a) (hn a)⟩
  have hc : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
  have hall : Set.range L = Set.univ := hc.closure_eq.symm.trans ((Dense.mono hr hd).closure_eq)
  intro v
  have hv : v ∈ Set.range L := by rw [hall]; trivial
  exact hv

/-- The complete ground equivalence using the original projection norm
read and the diagonal word's set integrals of its scalar coefficient.
The full general measurable Hilbert field is still an upstream input. -/
noncomputable def originalGroundEquiv (μ : Measure X) [IsFiniteMeasure μ]
    (P : Set X → K →L[ℂ] K) (ω : K) (eval : W → K) (F : W → Lp ℂ 2 μ)
    (hd : DenseRange eval)
    (hstar : ∀ s, MeasurableSet s → (P s).adjoint = P s)
    (hmul : ∀ s t, MeasurableSet s → MeasurableSet t → P s * P t = P (s ∩ t))
    (hnorm : ∀ s, MeasurableSet s → ‖P s ω‖ ^ 2 = μ.real s)
    (hpair : ∀ a (s : MSet X), ⟪P s ω,eval a⟫_ℂ = ∫ x in (s : Set X), F a x ∂μ)
    (hn : ∀ a, ‖eval a‖ = ‖F a‖) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] K := by
  let hgram := projection_gram μ P ω hstar hmul
    (expectation_from_projection_norm μ P ω hstar hmul hnorm)
  have h : ∀ a (s : MSet X), ⟪P s ω,eval a⟫_ℂ = ⟪indicator μ s,F a⟫_ℂ := by
    intro a s
    rw [hpair]
    exact (L2.inner_indicatorConstLp_one s.property (by finiteness) (F a)).symm
  exact LinearIsometryEquiv.ofSurjective (projectionIsometry μ P ω hgram)
    (projection_onto μ P ω eval F hd hgram h hn)

end DotD12ProjectionRead
#print axioms DotD12ProjectionRead.expectation_from_projection_norm
#print axioms DotD12ProjectionRead.projectionIsometry
#print axioms DotD12ProjectionRead.original_word_inner
#print axioms DotD12ProjectionRead.original_word_read
#print axioms DotD12ProjectionRead.projection_onto
#print axioms DotD12ProjectionRead.originalGroundEquiv
