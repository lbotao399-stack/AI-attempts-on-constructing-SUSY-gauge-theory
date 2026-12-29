import ObserverEvent

/-! The multiplicity event is Borel even if the window contains a
degenerate eigenvalue or either endpoint is an atom. Use finite frames
as closed witnesses, as in Sprint07FailureBorel for the hidden gap. -/

noncomputable section
open Set Module XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace
namespace XuGap.ObserverRank
set_option maxHeartbeats 2000000

variable {n p : ℕ}

abbrev Frame (n p : ℕ) := Fin p → ℝ × Fine n × ℝ

def Certifies (q τ : ℝ) (D : Fine n →L[ℂ] Fine n) (v : Frame n p) : Prop :=
  (∀ i j, ⟪(v i).2.1,(v j).2.1⟫_ℂ = if i = j then 1 else 0) ∧
  ∀ i, q ≤ (v i).1 ∧ 0 ≤ (v i).2.2 ∧ (v i).2.2 * (τ-(v i).1) = 1 ∧
      ∀ x, ⟪D x,D (v i).2.1⟫_ℂ = ((v i).1 : ℂ) * ⟪x,(v i).2.1⟫_ℂ

theorem closed_frames (q τ : ℝ) :
    IsClosed {z : (Fine n →L[ℂ] Fine n) × Frame n p | Certifies q τ z.1 z.2} := by
  unfold Certifies
  simp only [setOf_and,setOf_forall]
  refine (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun _ => (isClosed_le continuous_const ?_).inter
      ((isClosed_le continuous_const ?_).inter ((isClosed_eq ?_ continuous_const).inter
        (isClosed_iInter fun _ => isClosed_eq ?_ ?_))))
  all_goals fun_prop

theorem borel_frames (q τ : ℝ) :
    MeasurableSet {D : Fine n →L[ℂ] Fine n | ∃ v : Frame n p, Certifies q τ D v} := by
  let S := {z : (Fine n →L[ℂ] Fine n) × Frame n p | Certifies q τ z.1 z.2}
  haveI : FiniteDimensional ℂ (Fine n →L[ℂ] Fine n) :=
    FiniteDimensional.of_injective
      (ContinuousLinearMap.coeLM ℂ : (Fine n →L[ℂ] Fine n) →ₗ[ℂ] (Fine n →ₗ[ℂ] Fine n))
      ContinuousLinearMap.coe_injective
  haveI : ProperSpace (Fine n →L[ℂ] Fine n) := FiniteDimensional.proper ℂ _
  haveI : ProperSpace (Frame n p) := FiniteDimensional.proper ℝ _
  have hu : IsSigmaCompact (univ : Set ((Fine n →L[ℂ] Fine n) × Frame n p)) := by
    rw [← Metric.iUnion_closedBall_nat (0 : (Fine n →L[ℂ] Fine n) × Frame n p)]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun _ => isCompact_closedBall _ _)
  have hs : IsSigmaCompact S := hu.of_isClosed_subset (closed_frames q τ) (subset_univ _)
  have he : {D : Fine n →L[ℂ] Fine n | ∃ v : Frame n p, Certifies q τ D v} = Prod.fst '' S := by
    ext D
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨(D,v),hv,rfl⟩
    · rintro ⟨⟨D,v⟩,hv,rfl⟩
      exact ⟨v,hv⟩
  obtain ⟨K,hK,heq⟩ := hs.image continuous_fst
  rw [he,← heq]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

variable [NeZero n] (U : Config n) (q τ : ℝ)

theorem band_eigen (r : ℝ) (h : q ≤ r ∧ r < τ) (v : Fine n)
    (hv : ∀ x, ⟪dirac U x, dirac U v⟫_ℂ = (r : ℂ) * ⟪x,v⟫_ℂ) :
    band U q τ v = v := by
  apply (basis U).repr.injective
  apply PiLp.ext
  intro i
  rw [band_coordinate]
  split
  · rfl
  next hi =>
    have he := hv (basis U i)
    rw [← LinearMap.adjoint_inner_left (dirac U),native_eigen,inner_smul_left,
      Complex.conj_ofReal] at he
    have hne : (energy U i : ℂ) ≠ (r : ℂ) := by
      exact_mod_cast (show energy U i ≠ r by intro eq; exact hi (eq.symm ▸ h))
    rw [OrthonormalBasis.repr_apply_apply]
    exact ((mul_eq_mul_right_iff.mp he).resolve_left hne).symm

theorem frame_rank (v : Frame n p)
    (hv : Certifies q τ (dirac U).toContinuousLinearMap v) :
    p ≤ finrank ℂ (LinearMap.range (band U q τ)) := by
  let V := LinearMap.range (band U q τ)
  let x := fun i => (v i).2.1
  have hx : Orthonormal ℂ x := orthonormal_iff_ite.mpr hv.1
  have hm : Submodule.span ℂ (Set.range x) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    obtain ⟨hl,ha,he,hD⟩ := hv.2 i
    have hh : (v i).1 < τ := by
      by_contra! hb
      have h0 := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hb)
      linarith
    exact ⟨x i,band_eigen U q τ _ ⟨hl,hh⟩ _ hD⟩
  have ht := Submodule.finrank_mono hm
  rw [finrank_span_eq_card hx.linearIndependent,Fintype.card_fin] at ht
  exact ht

theorem rank_frame :
    ∃ p : ℕ, finrank ℂ (LinearMap.range (band U q τ)) ≤ p ∧
      ∃ v : Frame n p, Certifies q τ (dirac U).toContinuousLinearMap v := by
  let I := {i : Slot n // q ≤ energy U i ∧ energy U i < τ}
  let e := (Fintype.equivFin I).symm
  let l := fun i => (e i).val
  have hi : Function.Injective l := Subtype.val_injective.comp e.injective
  let x := (basis U) ∘ l
  have hx := (basis U).orthonormal.comp l hi
  refine ⟨Fintype.card I,?_,fun i => (energy U (l i),x i,(τ-energy U (l i))⁻¹),?_,?_⟩
  · have hm : LinearMap.range (band U q τ) ≤ Submodule.span ℂ (Set.range x) := by
      rintro _ ⟨z,rfl⟩
      rw [← (basis U).sum_repr (band U q τ z)]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [band_coordinate]
      split
      next h =>
        obtain ⟨j,hj⟩ := e.surjective ⟨i,h⟩
        have hji : l j = i := congrArg Subtype.val hj
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,by simp [x,hji]⟩)
      · simp
    have ht := Submodule.finrank_mono hm
    rw [finrank_span_eq_card hx.linearIndependent,Fintype.card_fin] at ht
    exact ht
  · exact orthonormal_iff_ite.mp hx
  · intro i
    have h : q ≤ energy U (l i) ∧ energy U (l i) < τ := (e i).property
    have hh := sub_pos.mpr h.2
    refine ⟨h.1,(inv_pos.mpr hh).le,inv_mul_cancel₀ hh.ne',?_⟩
    intro y
    change ⟪dirac U y,dirac U (basis U (l i))⟫_ℂ = _
    rw [← LinearMap.adjoint_inner_right,native_eigen,inner_smul_right]
    rfl

theorem measurable_excess {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)
    (r : ℕ) (hD : Measurable fun ω => (dirac (g ω)).toContinuousLinearMap) :
    MeasurableSet (excessRank g q τ r) := by
  have he : excessRank g q τ r =
      ⋃ p : ℕ, ⋃ _ : r < p, {ω | ∃ v : Frame n p,
        Certifies q τ (dirac (g ω)).toContinuousLinearMap v} := by
    ext ω
    simp only [mem_iUnion,mem_setOf_eq,exists_prop]
    constructor
    · intro h
      obtain ⟨p,hp,hv⟩ := rank_frame (g ω) q τ
      exact ⟨p,lt_of_lt_of_le h hp,hv⟩
    · rintro ⟨p,hp,v,hv⟩
      exact lt_of_lt_of_le hp (frame_rank (g ω) q τ v hv)
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    hD (borel_frames (p := p) q τ)

#print axioms XuGap.ObserverRank.closed_frames
#print axioms XuGap.ObserverRank.borel_frames
#print axioms XuGap.ObserverRank.band_eigen
#print axioms XuGap.ObserverRank.frame_rank
#print axioms XuGap.ObserverRank.rank_frame
#print axioms XuGap.ObserverRank.measurable_excess

end XuGap.ObserverRank
