import SelectedSector.EventRead

/-! Pass the entire invariant mass exclusion through the original
central projection. Boost invariance of a new Hilbert space is not
assumed. The projected vacuum space retains its full multiplicity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}
variable {R : Roster C T G}

variable (h : Sample R) (hs : ∀ᵐ l ∂C.ν, Translates (T l) (G l))
    (hΩ : ∀ᵐ l ∂C.ν, (T l).cut 0 (G l).vacuum = (G l).vacuum)
    {d : ℝ}

def allowed (d : ℝ) : Set FourMomentum :=
  {p | 0 ≤ p.1 ∧ (p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2)}

theorem closed_allowed (d : ℝ) : IsClosed (allowed d) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_eq continuous_id continuous_const).union (isClosed_le continuous_const
      ((continuous_fst.pow 2).sub (continuous_snd.norm.pow 2))))

omit [CompleteSpace H] [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem support_outside {μ : H → Measure FourMomentum} {E : Set FourMomentum}
    (h : jointSupport μ ⊆ E) (x : H) : μ x Eᶜ = 0 := by
  have ha : ∀ᵐ p ∂μ x, p ∈ jointSupport μ := by
    obtain ⟨b,hb,_,ht⟩ := TopologicalSpace.exists_countable_basis FourMomentum
    haveI := hb.to_subtype
    have h (i : b) : ∀ᵐ p ∂μ x, p ∈ i.val → μ x i.val ≠ 0 := by
      by_cases hi : μ x i.val = 0
      · have hh : ∀ᵐ p ∂μ x, p ∉ i.val := by
          rw [ae_iff]
          simpa only [not_not,setOf_mem_eq] using hi
        exact hh.mono fun _ hp hm => (hp hm).elim
      · exact Eventually.of_forall fun _ _ => hi
    filter_upwards [ae_all_iff.2 h] with p hp
    intro U hu hv
    obtain ⟨i,hi,hm,hs⟩ := ht.mem_nhds_iff.mp (hu.mem_nhds hv)
    exact ⟨x,fun he => hp ⟨i,hi⟩ hm (measure_mono_null hs he)⟩
  exact ae_iff.mp (show ∀ᵐ p ∂μ x, p ∈ E from ha.mono fun _ hp => h hp)

omit [CompleteSpace H] [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem contained {μ : H → Measure FourMomentum} {E : Set FourMomentum}
    (hE : IsClosed E) (h : ∀ x, μ x Eᶜ = 0) : jointSupport μ ⊆ E := by
  intro p hp
  by_contra he
  obtain ⟨x,hx⟩ := hp _ hE.isOpen_compl he
  exact hx (h x)

include h hs hΩ in
theorem Sample.central_mass {A : Set Λ} (hA : MeasurableSet A) :
    jointSupport (fun x => S.μ (C.p A x)) ⊆ allowed d ↔
      ∀ᵐ l ∂C.ν.restrict A, jointSupport (T l).μ ⊆ allowed d := by
  have hc := closed_allowed d
  have he := h.event_null_iff hs hΩ hA hc.measurableSet.compl
  constructor
  · intro hm
    exact (he.mp (support_outside hm)).mono fun _ hp => contained hc hp
  intro hm
  exact contained hc (he.mpr (hm.mono fun _ hl => support_outside hl))

#print axioms XuGap.SelectedSector.allowed
#print axioms XuGap.SelectedSector.closed_allowed
#print axioms XuGap.SelectedSector.support_outside
#print axioms XuGap.SelectedSector.contained
#print axioms XuGap.SelectedSector.Sample.central_mass
end XuGap.SelectedSector
