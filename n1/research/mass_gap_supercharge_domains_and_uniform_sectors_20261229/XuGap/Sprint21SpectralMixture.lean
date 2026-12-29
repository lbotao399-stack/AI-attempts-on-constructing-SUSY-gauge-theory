import XuGap.Sprint21CommonCut

/-!
# Passing a common cut to the actual mixed spectral measure

The interface is the vector-measure disintegration formula on Borel sets.
The result identifies exactly the global vectors fixed by the closed cut.
It also transports the invariant-mass bound without postulating a second
boost action on the mixture.
-/

noncomputable section
namespace XuGap.Sprint21
open MeasureTheory Filter Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type} {Λ : Type*} [MeasurableSpace Λ]

/-- Spectral registration on the same base measure and the same fibers.
The representative of each global vector is fixed for all Borel sets. -/
structure Disintegration (J : JointSpectrum H) (μ : Measure Λ) (F : Λ → Fiber ι κ) where
  sections : H → (t : Λ) → (F t).H
  measurable : ∀ v B, MeasurableSet B →
    AEMeasurable (fun t => (F t).J.μ (sections v t) B) μ
  law : ∀ v B, MeasurableSet B →
    J.μ v B = ∫⁻ t, (F t).J.μ (sections v t) B ∂μ

theorem fixed_iff (J : JointSpectrum H) (v : H) :
    J.cut 0 v = v ↔ J.μ v {p | 0 < p.1} = 0 := by
  letI := J.finite v
  let B : Set FourMomentum := {p | 0 < p.1}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_fst
  let g := fun p : FourMomentum => (1 : ℂ) - energySymbol 0 p
  have h1 : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,by simp⟩
  have hg : BoundedSymbol g := by
    refine ⟨measurable_const.sub (energySymbol_bounded 0).1,2,fun p => ?_⟩
    exact (norm_sub_le _ _).trans ((add_le_add (le_of_eq (norm_one (α := ℂ)))
      (energySymbol_unit 0 p)).trans (by norm_num))
  have hind : (fun p => ‖g p‖^2) = B.indicator (fun _ => (1:ℝ)) := by
    funext p
    by_cases h : 0 < p.1
    · simp [g,B,indicator,energySymbol,h,not_le.mpr h]
    · simp [g,B,indicator,energySymbol,h,le_of_not_gt h]
  have h := J.square hg v
  rw [hind, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
    show J.read g = 1 - J.cut 0 by
      rw [show J.read g = J.read (fun _ => 1) - J.read (energySymbol 0) from
        J.sub h1 (energySymbol_bounded 0), J.one]; rfl,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h
  change _ ↔ J.μ v B = 0
  rw [← measureReal_eq_zero_iff, ← h, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact eq_comm

/-- Every vector measure is carried by jointSupport. Second countability
turns the open neighborhoods witnessing a missing support point into a
countable null cover. -/
theorem support_null (J : JointSpectrum H) (v : H) {B : Set FourMomentum}
    (hB : ∀ p ∈ B, p ∉ jointSupport J.μ) : J.μ v B = 0 := by
  apply measure_null_of_locally_null
  intro p hp
  have h := hB p hp
  simp only [jointSupport,mem_setOf_eq] at h
  push_neg at h
  obtain ⟨U,hU,hu,hn⟩ := h
  exact ⟨U,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu),hn v⟩

variable {J : JointSpectrum H} {μ : Measure Λ} {F : Λ → Fiber ι κ}

theorem Disintegration.null_iff (r : Disintegration J μ F) (v : H)
    {B : Set FourMomentum} (hb : MeasurableSet B) :
    J.μ v B = 0 ↔ ∀ᵐ t ∂μ, (F t).J.μ (r.sections v t) B = 0 := by
  rw [r.law v B hb]
  exact lintegral_eq_zero_iff' (r.measurable v B hb)

/-- No rank-one condition on the mixture. -/
theorem mixture_at (r : Disintegration J μ F) {d : ℝ} (hd : 0 < d)
    (gap : ∀ᵐ t ∂μ, Gap (F t) d) :
    J.cut d = J.cut 0 ∧
    (∀ v, J.cut d v = v ↔ ∀ᵐ t ∂μ, r.sections v t ∈
      Submodule.span ℂ ({(F t).Ω} : Set (F t).H)) ∧
    ∀ p ∈ jointSupport J.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have cut : J.cut d = J.cut 0 := by
    apply equal_cuts J hd
    intro v
    apply (r.null_iff v ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))).mpr
    filter_upwards [gap] with t ht
    exact measure_empty _ _ ((F t).J.spectral _) ht.1 _
  refine ⟨cut,?_,?_⟩
  · intro v
    rw [cut, fixed_iff, r.null_iff v (measurableSet_lt measurable_const measurable_fst)]
    apply eventually_congr
    filter_upwards [gap] with t ht
    rw [← fixed_iff, ← ht.2.2.2.1, ht.2.1]
    constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨w,hw⟩
      change (F t).J.cut 0 w = _ at hw
      rw [← hw]
      exact ((F t).J.cut_band 0).idem w
  · intro p hp
    by_contra! h
    let B : Set FourMomentum := {q | q ≠ 0 ∧ q.1^2 - ‖q.2‖^2 < d^2}
    have op : IsOpen B := isOpen_ne_fun continuous_id continuous_const |>.inter
      (isOpen_lt ((continuous_fst.pow 2).sub (continuous_snd.norm.pow 2)) continuous_const)
    obtain ⟨v,hv⟩ := hp B op h
    apply hv
    apply (r.null_iff v op.measurableSet).mpr
    filter_upwards [gap] with t ht
    apply support_null
    intro q hq hsup
    exact (ht.2.2.2.2 q hsup).elim hq.1 (not_le_of_gt hq.2)

variable [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- One existential threshold before the almost-everywhere quantifier,
with both the global closed projection and global joint support. -/
theorem common_mixture (r : Disintegration J μ F) (c : Costs)
    {N : ℕ} (hN : 25 ≤ N) (hm : 2*c.m < N)
    (small : ∀ δ : ℝ, 0 < δ → ∃ e : ℝ, 0 < e ∧
      (∀ᵐ t ∂μ, Inputs (F t) e c) ∧ (∀ᵐ t ∂μ, magnitude (F t).D e ≤ δ * e^5)) :
    ∃ d : ℝ, 0 < d ∧ (∀ᵐ t ∂μ, Gap (F t) d) ∧ J.cut d = J.cut 0 ∧
      (∀ v, J.cut d v = v ↔ ∀ᵐ t ∂μ, r.sections v t ∈
        Submodule.span ℂ ({(F t).Ω} : Set (F t).H)) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨d,hd,h⟩ := common_positive μ F c hN hm small
  exact ⟨d,hd,h,mixture_at r hd h⟩

end XuGap.Sprint21

#print axioms XuGap.Sprint21.fixed_iff
#print axioms XuGap.Sprint21.support_null
#print axioms XuGap.Sprint21.Disintegration.null_iff
#print axioms XuGap.Sprint21.mixture_at
#print axioms XuGap.Sprint21.common_mixture
