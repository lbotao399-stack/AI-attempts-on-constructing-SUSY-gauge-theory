import ChargeLimit.HeatLocalForms

/-! Two smearing profiles may be interchanged inside either heat
split. Local extension is needed only on a large enough ball for
their compact supports and the mutual translates. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Metric

lemma inside_pair {f g : Profile} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    ∃ R, 0 < R ∧ Inside f R ∧ Inside g R := by
  obtain ⟨R,hR⟩ := (hf.isCompact.union hg.isCompact).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  exact ⟨max 1 R,lt_of_lt_of_le one_pos (le_max_left _ _),
    fun _ hx => mem_closedBall_zero_iff.mpr ((hR _ (Or.inl hx)).trans (le_max_right _ _)),
    fun _ hx => mem_closedBall_zero_iff.mpr ((hR _ (Or.inr hx)).trans (le_max_right _ _))⟩

lemma Inside.translate_mem {f : Profile} {R : ℝ} (hf : Inside f R) {a : Three} (ha : ‖a‖ ≤ R) :
    Inside (translate a f) (R+R) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have he := mem_closedBall_zero_iff.mp (hf (subset_tsupport _ (show f (x-a) ≠ 0 from hx)))
  rw [mem_closedBall_zero_iff]
  exact (sub_add_cancel x a) ▸ ((norm_add_le (x-a) a).trans (add_le_add he ha))

namespace Smeared
variable {K : Flow E} (A : Smeared K) {e R r s : ℝ} {f g : Profile}

lemma split (he : Scale e) (hf : HasCompactSupport (⇑f)) (a : Three) :
    A.read e (translate a f) = K.sand (e/2) a (A.read (e/2) f) := by
  have h := A.move _ _ he.half.1 he.half.1 ((add_halves e).le.trans he.2) _ hf a
  rwa [add_halves] at h

lemma translated (he : Scale e) (hf : HasCompactSupport (⇑f)) :
    Continuous fun a => A.read e (translate a f) := by
  simp_rw [A.split he hf]
  exact K.sand_spatial he.half.1 _

lemma translation_bound (he : Scale e) (hf : HasCompactSupport (⇑f)) (a : Three) :
    ‖A.read e (translate a f) - A.read e f‖ ≤ 8 * ‖a‖ / e * ‖A.read (e/2) f‖ := by
  have h := K.sand_move he.1 a (A.read (e/2) f)
  rwa [← A.split he hf,← A.split he hf,translate_zero] at h

variable [CompleteSpace E]

theorem exchange (he : Scale e) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ a, g a • A.read e (translate a f)) = ∫ a, f a • A.read e (translate a g) := by
  obtain ⟨R,hR,hf',hg'⟩ := inside_pair hf hg
  obtain ⟨L,hL⟩ := A.local_extension he (add_pos hR hR)
  have hi {u v : Profile} (hu : Inside u R) (hv : Inside v R) :
      (∫ a, v a • L (translate a u)) = ∫ a, v a • A.read e (translate a u) := by
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : v a = 0
    · rw [ha,zero_smul,zero_smul]
    rw [hL _ (hu.translate_mem (mem_closedBall_zero_iff.mp (hv (subset_tsupport _ ha))))]
  exact (hi hf' hg').symm.trans ((convolution L hf hg).trans (hi hg' hf'))

def probe (e r : ℝ) := A.read e (mollifier r)

def mixed (e r s : ℝ) :=
  mean s (fun a => A.read e (translate a (mollifier r)))

lemma mixed_comm (he : Scale e) (hr : Scale r) (hs : Scale s) :
    A.mixed e r s = A.mixed e s r :=
  A.exchange he (mollifier_compact hr.1) (mollifier_compact hs.1)

omit [CompleteSpace E] in
lemma mixed_norm (he : Scale e) (hr : Scale r) (hs : Scale s) :
    ‖A.mixed e r s‖ ≤ ‖A.probe (e/2) r‖ := by
  refine mean_norm hs.1 fun a _ => ?_
  rw [A.split he (mollifier_compact hr.1)]
  exact K.sand_norm he.half.1 _ _

lemma mixed_error (he : Scale e) (hr : Scale r) (hs : Scale s) :
    dist (A.mixed e r s) (A.probe e r) ≤ 8*s/e * ‖A.probe (e/2) r‖ := by
  refine mean_diff hs.1 (A.translated he (mollifier_compact hr.1)) _ fun a ha => ?_
  have hp := he.1
  exact (A.translation_bound he (mollifier_compact hr.1) a).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))

end Smeared
end ChargeLimit.Heat
